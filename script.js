const canvas = document.getElementById("gameCanvas");
const ctx = canvas.getContext("2d");

const startButton = document.getElementById("startButton");
const restartButton = document.getElementById("restartButton");
const statusText = document.getElementById("statusText");
const bestScoreText = document.getElementById("bestScore");
const currentScoreText = document.getElementById("currentScore");
const inventoryList = document.getElementById("inventoryList");
const messageText = document.getElementById("messageText");
const missionList = document.getElementById("missionList");

const TILE_SIZE = 32;
const COLS = 24;
const ROWS = 18;
const BEST_SCORE_KEY = "mogura-best-score";
const MAX_LAYOUT_ATTEMPTS = 60;

const GUARD_VISION = {
  normalRange: 4.2,
  normalHalfAngle: Math.PI / 5.5,
  cloakRange: 2.8,
  cloakHalfAngle: Math.PI / 8
};

const TILE = {
  GRASS: 0,
  WALL: 1,
  FLOOR: 2,
  FURNITURE: 3,
  DOOR_CLOSED: 4,
  DOOR_OPEN: 5,
  LOCKED_DOOR: 6
};

const DIRECTIONS = [
  { x: 0, y: -1, angle: -Math.PI / 2, label: "上" },
  { x: 1, y: 0, angle: 0, label: "右" },
  { x: 0, y: 1, angle: Math.PI / 2, label: "下" },
  { x: -1, y: 0, angle: Math.PI, label: "左" }
];

const ITEM_DEFS = {
  key: {
    label: "金のカギ",
    color: "#ffcf5c",
    detail: "鍵付きドアを開けるために必要。"
  },
  cloak: {
    label: "しのびマント",
    color: "#c77dff",
    detail: "12秒だけ敵の視野が狭くなる。"
  },
  relic: {
    label: "お宝",
    color: "#ff5d73",
    detail: "全部集めて外へ出ればクリア。"
  },
  clock: {
    label: "懐中時計",
    color: "#7ae582",
    detail: "10秒だけ敵が遅くなり、スコアも増える。"
  }
};

const game = {
  state: "idle",
  grid: [],
  doors: [],
  items: [],
  guards: [],
  patrolNodes: [],
  guardPathTiles: new Set(),
  reservedTiles: new Set(),
  rooms: {},
  layout: null,
  player: null,
  startTime: 0,
  bestScore: 0,
  score: 0,
  requiredRelics: 0,
  effects: {
    cloakUntil: 0,
    slowUntil: 0
  },
  exitZone: null,
  message: "準備ができたらスタートを押してください。"
};

const keys = {
  forward: false,
  backward: false,
  turnLeft: false,
  turnRight: false
};

let lastTime = 0;
let animationFrameId = 0;

// 小さい乱数関数をまとめておくと、マップ作りで使いやすい。
function randInt(min, max) {
  return Math.floor(Math.random() * (max - min + 1)) + min;
}

function choice(list) {
  return list[randInt(0, list.length - 1)];
}

function clamp(value, min, max) {
  return Math.max(min, Math.min(max, value));
}

function tileKey(x, y) {
  return `${x},${y}`;
}

function resetControls() {
  keys.forward = false;
  keys.backward = false;
  keys.turnLeft = false;
  keys.turnRight = false;
}

function loadBestScore() {
  const saved = Number(localStorage.getItem(BEST_SCORE_KEY) || "0");
  game.bestScore = Number.isFinite(saved) ? saved : 0;
  bestScoreText.textContent = String(game.bestScore);
}

function setMessage(text) {
  game.message = text;
  messageText.textContent = text;
}

function updateStatus(text) {
  statusText.textContent = text;
}

function isBlockingTile(tile) {
  return tile === TILE.WALL || tile === TILE.FURNITURE || tile === TILE.DOOR_CLOSED || tile === TILE.LOCKED_DOOR;
}

function isWalkableTile(tile) {
  return tile === TILE.GRASS || tile === TILE.FLOOR || tile === TILE.DOOR_OPEN;
}

function isPassableForPath(tile, hasKey = false) {
  if (tile === TILE.WALL || tile === TILE.FURNITURE) {
    return false;
  }
  if (tile === TILE.LOCKED_DOOR) {
    return hasKey;
  }
  return true;
}

function makeGrid() {
  return Array.from({ length: ROWS }, () => Array(COLS).fill(TILE.GRASS));
}

function setTile(x, y, value) {
  if (y >= 0 && y < ROWS && x >= 0 && x < COLS) {
    if (!game.grid[y]) {
      game.grid[y] = Array(COLS).fill(TILE.GRASS);
    }
    game.grid[y][x] = value;
  }
}

function getTile(x, y) {
  if (y < 0 || y >= ROWS || x < 0 || x >= COLS) {
    return TILE.WALL;
  }
  if (!game.grid[y]) {
    return TILE.GRASS;
  }
  return game.grid[y][x];
}

// 部屋の床タイル一覧を作っておくと、家具やアイテムを置きやすい。
function collectRoomTiles(room) {
  const tiles = [];
  for (let y = room.y1; y <= room.y2; y += 1) {
    for (let x = room.x1; x <= room.x2; x += 1) {
      if (getTile(x, y) === TILE.FLOOR) {
        tiles.push({ x, y });
      }
    }
  }
  return tiles;
}

function reserveTile(x, y) {
  if (x >= 0 && x < COLS && y >= 0 && y < ROWS) {
    game.reservedTiles.add(tileKey(x, y));
  }
}

function isReservedTile(x, y) {
  return game.reservedTiles.has(tileKey(x, y));
}

function reserveDoorArea(x, y) {
  reserveTile(x, y);
  [
    { x: 1, y: 0 },
    { x: -1, y: 0 },
    { x: 0, y: 1 },
    { x: 0, y: -1 }
  ].forEach((dir) => reserveTile(x + dir.x, y + dir.y));
}

function buildReachableSet(hasKey = false) {
  const visited = new Set();
  if (!game.player) {
    return visited;
  }

  const start = {
    x: Math.floor(game.player.x),
    y: Math.floor(game.player.y)
  };
  const queue = [start];
  visited.add(tileKey(start.x, start.y));

  while (queue.length > 0) {
    const current = queue.shift();
    [
      { x: 1, y: 0 },
      { x: -1, y: 0 },
      { x: 0, y: 1 },
      { x: 0, y: -1 }
    ].forEach((dir) => {
      const nextX = current.x + dir.x;
      const nextY = current.y + dir.y;
      const key = tileKey(nextX, nextY);
      if (visited.has(key)) {
        return;
      }

      if (!isPassableForPath(getTile(nextX, nextY), hasKey)) {
        return;
      }

      visited.add(key);
      queue.push({ x: nextX, y: nextY });
    });
  }

  return visited;
}

function getVisionSettings() {
  if (isCloakActive()) {
    return {
      range: GUARD_VISION.cloakRange,
      halfAngle: GUARD_VISION.cloakHalfAngle
    };
  }

  return {
    range: GUARD_VISION.normalRange,
    halfAngle: GUARD_VISION.normalHalfAngle
  };
}

function createRoomPatrol(room, padding = 1) {
  const x1 = room.x1 + padding;
  const y1 = room.y1 + padding;
  const x2 = room.x2 - padding;
  const y2 = room.y2 - padding;
  const safeX1 = Math.min(x1, room.x2);
  const safeY1 = Math.min(y1, room.y2);
  const safeX2 = Math.max(x2, room.x1);
  const safeY2 = Math.max(y2, room.y1);
  const midX = Math.round((safeX1 + safeX2) / 2);
  const midY = Math.round((safeY1 + safeY2) / 2);

  if (safeX2 - safeX1 >= 2 && safeY2 - safeY1 >= 2) {
    return [
      { x: safeX1, y: safeY1 },
      { x: safeX2, y: safeY1 },
      { x: safeX2, y: safeY2 },
      { x: safeX1, y: safeY2 }
    ];
  }

  if (safeX2 > safeX1) {
    return [
      { x: safeX1, y: midY },
      { x: safeX2, y: midY }
    ];
  }

  if (safeY2 > safeY1) {
    return [
      { x: midX, y: safeY1 },
      { x: midX, y: safeY2 }
    ];
  }

  return [{ x: midX, y: midY }];
}

function collectPathTiles(path) {
  const tiles = [];

  path.forEach((point, index) => {
    const next = path[(index + 1) % path.length];
    const stepX = Math.sign(next.x - point.x);
    const stepY = Math.sign(next.y - point.y);
    let x = point.x;
    let y = point.y;
    tiles.push({ x, y });

    while (x !== next.x || y !== next.y) {
      x += stepX;
      y += stepY;
      tiles.push({ x, y });
    }
  });

  return tiles;
}

function createGuardPlans(rooms) {
  return [
    createRoomPatrol(rooms.frontRight, 1),
    createRoomPatrol(rooms.backLeft, 1),
    createRoomPatrol(rooms.backRight, 1)
  ];
}

function registerGuardPaths(paths) {
  game.guardPathTiles = new Set();
  paths.forEach((path) => {
    collectPathTiles(path).forEach((point) => {
      if (getTile(point.x, point.y) === TILE.FLOOR) {
        game.guardPathTiles.add(tileKey(point.x, point.y));
        reserveTile(point.x, point.y);
      }
    });
  });
}

function isGuardPathTile(x, y) {
  return game.guardPathTiles.has(tileKey(x, y));
}

function carveDoor(x, y, locked = false) {
  setTile(x, y, locked ? TILE.LOCKED_DOOR : TILE.DOOR_CLOSED);
  game.doors.push({ x, y, locked });
}

function buildHouseLayout() {
  game.grid = makeGrid();
  game.doors = [];
  game.items = [];
  game.guards = [];
  game.patrolNodes = [];
  game.guardPathTiles = new Set();
  game.reservedTiles = new Set();
  game.effects.cloakUntil = 0;
  game.effects.slowUntil = 0;

  const house = {
    x: randInt(4, 5),
    y: randInt(2, 3),
    w: randInt(14, 15),
    h: randInt(11, 12)
  };

  for (let y = house.y; y < house.y + house.h; y += 1) {
    for (let x = house.x; x < house.x + house.w; x += 1) {
      const edge =
        x === house.x ||
        y === house.y ||
        x === house.x + house.w - 1 ||
        y === house.y + house.h - 1;
      setTile(x, y, edge ? TILE.WALL : TILE.FLOOR);
    }
  }

  const splitX = house.x + randInt(6, 8);
  const splitY = house.y + randInt(4, 6);

  for (let y = house.y + 1; y < house.y + house.h - 1; y += 1) {
    setTile(splitX, y, TILE.WALL);
  }

  for (let x = house.x + 1; x < house.x + house.w - 1; x += 1) {
    setTile(x, splitY, TILE.WALL);
  }

  const frontDoorX = randInt(house.x + 2, splitX - 2);
  const frontDoorY = house.y + house.h - 1;
  carveDoor(frontDoorX, frontDoorY, false);

  const frontConnectorY = randInt(splitY + 2, house.y + house.h - 3);
  const backLockedConnectorY = randInt(house.y + 2, splitY - 2);
  const leftConnectorX = randInt(house.x + 2, splitX - 2);

  carveDoor(splitX, frontConnectorY, false);
  carveDoor(splitX, backLockedConnectorY, true);
  carveDoor(leftConnectorX, splitY, false);

  game.layout = {
    house,
    splitX,
    splitY,
    frontDoorX,
    frontDoorY
  };

  game.rooms = {
    frontLeft: { x1: house.x + 1, y1: splitY + 1, x2: splitX - 1, y2: house.y + house.h - 2 },
    frontRight: { x1: splitX + 1, y1: splitY + 1, x2: house.x + house.w - 2, y2: house.y + house.h - 2 },
    backLeft: { x1: house.x + 1, y1: house.y + 1, x2: splitX - 1, y2: splitY - 1 },
    backRight: { x1: splitX + 1, y1: house.y + 1, x2: house.x + house.w - 2, y2: splitY - 1 }
  };

  game.doors.forEach((door) => reserveDoorArea(door.x, door.y));

  const guardPlans = createGuardPlans(game.rooms);
  registerGuardPaths(guardPlans);

  addFurniture(game.rooms.frontLeft, 3);
  addFurniture(game.rooms.frontRight, 3);
  addFurniture(game.rooms.backLeft, 4);
  addFurniture(game.rooms.backRight, 4);
  addCorridorObstacles(house, splitX, splitY);

  game.exitZone = {
    x1: frontDoorX - 1,
    y1: house.y + house.h,
    x2: frontDoorX + 1,
    y2: Math.min(ROWS - 1, house.y + house.h + 2)
  };

  createPlayer(frontDoorX, frontDoorY);
  placeItems();
  placeGuards(guardPlans);
  return inspectCurrentLayout().valid;
}

// 家具はランダムな形で置いて、家の中を通りにくくする。
function addFurniture(room, count) {
  let tries = 0;
  let added = 0;
  while (tries < 100 && added < count) {
    tries += 1;
    const width = randInt(1, 2);
    const height = randInt(1, 2);
    const startX = randInt(room.x1, room.x2 - width + 1);
    const startY = randInt(room.y1, room.y2 - height + 1);
    let canPlace = true;

    for (let y = startY - 1; y <= startY + height; y += 1) {
      for (let x = startX - 1; x <= startX + width; x += 1) {
        const tile = getTile(x, y);
        if (tile !== TILE.FLOOR || isReservedTile(x, y) || isGuardPathTile(x, y)) {
          canPlace = false;
        }
      }
    }

    if (!canPlace) {
      continue;
    }

    for (let y = startY; y < startY + height; y += 1) {
      for (let x = startX; x < startX + width; x += 1) {
        setTile(x, y, TILE.FURNITURE);
      }
    }
    added += 1;
  }
}

function addCorridorObstacles(house, splitX, splitY) {
  const candidates = [
    { x: splitX - 2, y: splitY + 2 },
    { x: splitX + 2, y: splitY - 2 },
    { x: splitX + 3, y: splitY + 2 },
    { x: splitX - 3, y: splitY - 2 }
  ];

  candidates.forEach((cell) => {
    if (Math.random() > 0.5 && getTile(cell.x, cell.y) === TILE.FLOOR && !isReservedTile(cell.x, cell.y)) {
      setTile(cell.x, cell.y, TILE.FURNITURE);
    }
  });

  const extraWallY = clamp(splitY + randInt(-2, 2), house.y + 2, house.y + house.h - 3);
  for (let x = splitX + 2; x < splitX + 4; x += 1) {
    if (getTile(x, extraWallY) === TILE.FLOOR && Math.random() > 0.45 && !isReservedTile(x, extraWallY)) {
      setTile(x, extraWallY, TILE.FURNITURE);
    }
  }
}

function getFreeTiles(room) {
  return collectRoomTiles(room).filter((tile) => {
    if (isGuardPathTile(tile.x, tile.y) || isReservedTile(tile.x, tile.y)) {
      return false;
    }
    for (const item of game.items) {
      if (item.x === tile.x && item.y === tile.y) {
        return false;
      }
    }
    return true;
  });
}

function farthestReachableTile(room, requireKey = false) {
  const reachable = buildReachableSet(requireKey);
  const tiles = getFreeTiles(room).filter((tile) => reachable.has(tileKey(tile.x, tile.y)));
  const center = { x: (room.x1 + room.x2) / 2, y: (room.y1 + room.y2) / 2 };
  const spawn = game.player ? { x: game.player.x, y: game.player.y } : center;

  tiles.sort((a, b) => {
    const scoreA = Math.hypot(a.x - center.x, a.y - center.y) + Math.hypot(a.x - spawn.x, a.y - spawn.y) * 0.5;
    const scoreB = Math.hypot(b.x - center.x, b.y - center.y) + Math.hypot(b.x - spawn.x, b.y - spawn.y) * 0.5;
    return scoreB - scoreA;
  });
  return tiles[0];
}

function addItem(type, room, required = false, requireKey = false) {
  const tile = farthestReachableTile(room, requireKey) || choice(getFreeTiles(room));
  if (!tile) {
    return;
  }
  game.items.push({
    x: tile.x,
    y: tile.y,
    type,
    required,
    collected: false,
    pulse: Math.random() * Math.PI * 2
  });
}

function placeItems() {
  addItem("key", game.rooms.frontRight, false, false);
  addItem("cloak", game.rooms.backLeft, false, false);
  addItem("clock", game.rooms.frontLeft, false, false);
  addItem("relic", game.rooms.backRight, true, true);
  addItem("relic", game.rooms.frontRight, true, false);
  addItem("relic", game.rooms.backLeft, true, false);
  game.requiredRelics = game.items.filter((item) => item.required).length;
}

function findSpawnTile(room) {
  const options = collectRoomTiles(room).filter((tile) => {
    return !isBlockingTile(getTile(tile.x, tile.y));
  });
  return choice(options);
}

function makeGuard(path, speed) {
  const first = path[0];
  const second = path[1] || first;
  return {
    x: first.x + 0.5,
    y: first.y + 0.5,
    path,
    pathIndex: 1,
    speed,
    baseSpeed: speed,
    facing: Math.atan2(second.y - first.y, second.x - first.x),
    pause: randInt(200, 600)
  };
}

function placeGuards(guardPlans) {
  game.guards = [
    makeGuard(guardPlans[0], 1.15),
    makeGuard(guardPlans[1], 0.95),
    makeGuard(guardPlans[2], 0.92)
  ];
}

function createPlayer(frontDoorX, frontDoorY) {
  game.player = {
    x: frontDoorX + 0.5,
    y: frontDoorY + 2.3,
    dirIndex: 0,
    speed: 2.8,
    turnCooldown: 0,
    inventory: [],
    relics: 0,
    scoreBonus: 0
  };
}

function hasItem(type) {
  return game.player.inventory.includes(type);
}

function startGame() {
  if (animationFrameId) {
    cancelAnimationFrame(animationFrameId);
    animationFrameId = 0;
  }
  resetControls();
  let built = false;
  for (let attempt = 0; attempt < MAX_LAYOUT_ATTEMPTS; attempt += 1) {
    built = buildHouseLayout();
    if (built) {
      break;
    }
  }

  if (!built) {
    buildHouseLayout();
  }

  game.state = "running";
  game.startTime = performance.now();
  game.score = 0;
  lastTime = 0;
  updateStatus("プレイ中");
  currentScoreText.textContent = "0";
  updateInventory();
  updateMission();
  setMessage("家の中に潜入して、お宝を集めてから外へ逃げよう。");
  animationFrameId = requestAnimationFrame(gameLoop);
}

function restartGame() {
  startGame();
}

function updateMission() {
  const leftRelics = game.requiredRelics - game.player.relics;
  missionList.innerHTML = "";
  const missions = [
    `残りのお宝: ${leftRelics}個`,
    hasItem("key") ? "金のカギ: 取得済み" : "金のカギ: まだ見つけていない",
    isCloakActive() ? "しのびマント: 発動中" : "しのびマント: 未発動",
    "全部集めたら家の外に戻って Space"
  ];

  missions.forEach((text) => {
    const li = document.createElement("li");
    li.textContent = text;
    missionList.appendChild(li);
  });
}

function updateInventory() {
  inventoryList.innerHTML = "";
  if (game.player.inventory.length === 0 && game.player.relics === 0) {
    const li = document.createElement("li");
    li.textContent = "まだ何も持っていません";
    inventoryList.appendChild(li);
    return;
  }

  game.player.inventory.forEach((type) => {
    const li = document.createElement("li");
    li.textContent = `${ITEM_DEFS[type].label} - ${ITEM_DEFS[type].detail}`;
    inventoryList.appendChild(li);
  });

  if (game.player.relics > 0) {
    const li = document.createElement("li");
    li.textContent = `お宝 ${game.player.relics}/${game.requiredRelics} 個`;
    inventoryList.appendChild(li);
  }
}

function tryTurn(delta) {
  if (game.player.turnCooldown > 0) {
    return;
  }
  game.player.dirIndex = (game.player.dirIndex + delta + DIRECTIONS.length) % DIRECTIONS.length;
  game.player.turnCooldown = 0.12;
}

function movePlayer(direction, deltaTime) {
  const facing = DIRECTIONS[game.player.dirIndex];
  const step = game.player.speed * deltaTime * direction;
  const nextX = game.player.x + facing.x * step;
  const nextY = game.player.y + facing.y * step;
  attemptMovePlayer(nextX, nextY);
}

// 角で引っかかりにくいように、X と Y を分けて判定する。
function attemptMovePlayer(nextX, nextY) {
  const radius = 0.28;

  const canMoveX =
    isPositionWalkable(nextX - radius, game.player.y - radius) &&
    isPositionWalkable(nextX + radius, game.player.y - radius) &&
    isPositionWalkable(nextX - radius, game.player.y + radius) &&
    isPositionWalkable(nextX + radius, game.player.y + radius);

  if (canMoveX) {
    game.player.x = nextX;
  }

  const canMoveY =
    isPositionWalkable(game.player.x - radius, nextY - radius) &&
    isPositionWalkable(game.player.x + radius, nextY - radius) &&
    isPositionWalkable(game.player.x - radius, nextY + radius) &&
    isPositionWalkable(game.player.x + radius, nextY + radius);

  if (canMoveY) {
    game.player.y = nextY;
  }
}

function isPositionWalkable(x, y) {
  const tileX = Math.floor(x);
  const tileY = Math.floor(y);
  return isWalkableTile(getTile(tileX, tileY));
}

function updatePlayer(deltaTime) {
  if (game.player.turnCooldown > 0) {
    game.player.turnCooldown -= deltaTime;
  }

  if (keys.turnLeft) {
    tryTurn(-1);
  }
  if (keys.turnRight) {
    tryTurn(1);
  }
  if (keys.forward) {
    movePlayer(1, deltaTime);
  }
  if (keys.backward) {
    movePlayer(-1, deltaTime);
  }
}

function updateGuards(deltaTime) {
  const speedRate = isSlowActive() ? 0.5 : 1;

  game.guards.forEach((guard) => {
    if (guard.pause > 0) {
      guard.pause -= deltaTime * 1000;
      return;
    }

    const target = guard.path[guard.pathIndex];
    const dx = target.x + 0.5 - guard.x;
    const dy = target.y + 0.5 - guard.y;
    const distance = Math.hypot(dx, dy);

    if (distance < 0.05) {
      guard.pathIndex = (guard.pathIndex + 1) % guard.path.length;
      guard.pause = randInt(150, 500);
      return;
    }

    const step = Math.min(distance, guard.speed * speedRate * deltaTime);
    guard.facing = Math.atan2(dy, dx);
    const nextX = guard.x + (dx / distance) * step;
    const nextY = guard.y + (dy / distance) * step;

    if (!canGuardStandAt(nextX, nextY)) {
      guard.pathIndex = (guard.pathIndex + 1) % guard.path.length;
      guard.pause = randInt(250, 500);
      return;
    }

    guard.x = nextX;
    guard.y = nextY;
  });
}

function isCloakActive() {
  return performance.now() < game.effects.cloakUntil;
}

function isSlowActive() {
  return performance.now() < game.effects.slowUntil;
}

function canGuardStandAt(x, y) {
  return getTile(Math.floor(x), Math.floor(y)) === TILE.FLOOR;
}

function checkForDetection() {
  const vision = getVisionSettings();

  for (const guard of game.guards) {
    const dx = game.player.x - guard.x;
    const dy = game.player.y - guard.y;
    const distance = Math.hypot(dx, dy);

    if (distance > vision.range) {
      continue;
    }

    const angleToPlayer = Math.atan2(dy, dx);
    const angleDiff = normalizeAngle(angleToPlayer - guard.facing);
    if (Math.abs(angleDiff) > vision.halfAngle) {
      continue;
    }

    if (hasLineOfSight(guard.x, guard.y, game.player.x, game.player.y)) {
      gameOver();
      return true;
    }
  }

  return false;
}

function normalizeAngle(angle) {
  let value = angle;
  while (value > Math.PI) {
    value -= Math.PI * 2;
  }
  while (value < -Math.PI) {
    value += Math.PI * 2;
  }
  return value;
}

// 視線の途中に壁や閉じたドアがあるかを見る。
function hasLineOfSight(x1, y1, x2, y2) {
  const steps = Math.ceil(Math.hypot(x2 - x1, y2 - y1) * 8);
  for (let i = 1; i < steps; i += 1) {
    const t = i / steps;
    const x = x1 + (x2 - x1) * t;
    const y = y1 + (y2 - y1) * t;
    const tile = getTile(Math.floor(x), Math.floor(y));
    if (isBlockingTile(tile)) {
      return false;
    }
  }
  return true;
}

function interact() {
  if (game.state !== "running") {
    return;
  }

  const facing = DIRECTIONS[game.player.dirIndex];
  const frontTileX = Math.floor(game.player.x + facing.x * 0.9);
  const frontTileY = Math.floor(game.player.y + facing.y * 0.9);
  const tile = getTile(frontTileX, frontTileY);

  if (tile === TILE.DOOR_CLOSED) {
    setTile(frontTileX, frontTileY, TILE.DOOR_OPEN);
    setMessage("ドアを開けた。");
    return;
  }

  if (tile === TILE.DOOR_OPEN) {
    setTile(frontTileX, frontTileY, TILE.DOOR_CLOSED);
    setMessage("ドアを閉めた。");
    return;
  }

  if (tile === TILE.LOCKED_DOOR) {
    if (hasItem("key")) {
      setTile(frontTileX, frontTileY, TILE.DOOR_OPEN);
      setMessage("金のカギで鍵付きドアを開けた。");
    } else {
      setMessage("鍵付きドアだ。先に金のカギを探そう。");
    }
    return;
  }

  const item = game.items.find((entry) => {
    if (entry.collected) {
      return false;
    }
    return Math.hypot(entry.x + 0.5 - game.player.x, entry.y + 0.5 - game.player.y) < 1;
  });

  if (item) {
    collectItem(item);
    return;
  }

  if (canEscape()) {
    winGame();
    return;
  }

  setMessage("近くに使えるものはない。");
}

function collectItem(item) {
  item.collected = true;

  if (item.type === "relic") {
    game.player.relics += 1;
    setMessage(`お宝を回収した。残り ${game.requiredRelics - game.player.relics} 個。`);
  } else {
    game.player.inventory.push(item.type);
    setMessage(`${ITEM_DEFS[item.type].label} を手に入れた。${ITEM_DEFS[item.type].detail}`);
  }

  if (item.type === "cloak") {
    game.effects.cloakUntil = performance.now() + 12000;
  }

  if (item.type === "clock") {
    game.player.scoreBonus += 180;
    game.effects.slowUntil = performance.now() + 10000;
  }

  updateInventory();
  updateMission();
}

function canEscape() {
  if (game.player.relics < game.requiredRelics) {
    return false;
  }

  return (
    game.player.x >= game.exitZone.x1 &&
    game.player.x <= game.exitZone.x2 + 1 &&
    game.player.y >= game.exitZone.y1 &&
    game.player.y <= game.exitZone.y2 + 1
  );
}

function calculateScore(includeTimeBonus = false) {
  const baseScore = game.player.relics * 350 + game.player.scoreBonus;
  if (!includeTimeBonus) {
    return baseScore;
  }
  const elapsedSeconds = (performance.now() - game.startTime) / 1000;
  const timeBonus = Math.max(0, Math.round(800 - elapsedSeconds * 12));
  return baseScore + timeBonus;
}

function inspectCurrentLayout() {
  const problems = [];
  const reachableWithoutKey = buildReachableSet(false);
  const reachableWithKey = buildReachableSet(true);

  const requiredWithoutKey = ["key", "clock", "cloak"];
  requiredWithoutKey.forEach((type) => {
    const item = game.items.find((entry) => entry.type === type);
    if (!item || !reachableWithoutKey.has(tileKey(item.x, item.y))) {
      problems.push(`${type} が鍵なしで到達不能`);
    }
  });

  const relics = game.items.filter((entry) => entry.type === "relic");
  if (relics.length !== game.requiredRelics) {
    problems.push("お宝の配置数が不足");
  }

  relics.forEach((item, index) => {
    if (!reachableWithKey.has(tileKey(item.x, item.y))) {
      problems.push(`お宝 ${index + 1} が回収不能`);
    }
  });

  Object.entries(game.rooms).forEach(([name, room]) => {
    const roomReachable = collectRoomTiles(room).some((tile) => reachableWithKey.has(tileKey(tile.x, tile.y)));
    if (!roomReachable) {
      problems.push(`${name} に入れない`);
    }
  });

  game.guards.forEach((guard, index) => {
    const guardTile = tileKey(Math.floor(guard.x), Math.floor(guard.y));
    if (!reachableWithKey.has(guardTile)) {
      problems.push(`警備員 ${index + 1} が変な場所にいる`);
    }

    collectPathTiles(guard.path).forEach((point) => {
      if (getTile(point.x, point.y) !== TILE.FLOOR) {
        problems.push(`警備員 ${index + 1} の巡回路が壁やドアに重なる`);
      }
    });
  });

  const exitReachable = reachableWithKey.has(tileKey(game.exitZone.x1 + 1, game.exitZone.y1));
  if (!exitReachable) {
    problems.push("出口へ戻れない");
  }

  return {
    valid: problems.length === 0,
    problems,
    reachableWithoutKey: reachableWithoutKey.size,
    reachableWithKey: reachableWithKey.size
  };
}

function updateScore() {
  if (!game.player || game.startTime === 0) {
    return;
  }
  game.score = calculateScore();
  currentScoreText.textContent = String(game.score);
}

function winGame() {
  game.score = calculateScore(true);
  currentScoreText.textContent = String(game.score);
  game.state = "won";
  updateStatus("クリア");
  if (game.score > game.bestScore) {
    game.bestScore = game.score;
    localStorage.setItem(BEST_SCORE_KEY, String(game.bestScore));
    bestScoreText.textContent = String(game.bestScore);
  }
  setMessage(`脱出成功。スコアは ${game.score} 点。最高スコアをねらってもう一度遊べる。`);
}

function gameOver() {
  game.state = "lost";
  updateStatus("ゲームオーバー");
  setMessage("警備員に見つかった。リスタートして別の家に再挑戦しよう。");
}

function drawTile(x, y, tile) {
  const px = x * TILE_SIZE;
  const py = y * TILE_SIZE;

  if (tile === TILE.GRASS) {
    ctx.fillStyle = "#183a2d";
    ctx.fillRect(px, py, TILE_SIZE, TILE_SIZE);
    ctx.fillStyle = "rgba(255,255,255,0.04)";
    ctx.fillRect(px + 6, py + 8, 4, 4);
    ctx.fillRect(px + 18, py + 17, 3, 3);
    return;
  }

  if (tile === TILE.FLOOR) {
    ctx.fillStyle = "#6c8f76";
    ctx.fillRect(px, py, TILE_SIZE, TILE_SIZE);
    ctx.strokeStyle = "rgba(255,255,255,0.05)";
    ctx.strokeRect(px + 0.5, py + 0.5, TILE_SIZE - 1, TILE_SIZE - 1);
    return;
  }

  if (tile === TILE.WALL) {
    ctx.fillStyle = "#5d3f31";
    ctx.fillRect(px, py, TILE_SIZE, TILE_SIZE);
    ctx.fillStyle = "rgba(0,0,0,0.2)";
    ctx.fillRect(px + 4, py + 4, TILE_SIZE - 8, TILE_SIZE - 8);
    return;
  }

  if (tile === TILE.FURNITURE) {
    ctx.fillStyle = "#7f5539";
    ctx.fillRect(px + 3, py + 3, TILE_SIZE - 6, TILE_SIZE - 6);
    ctx.fillStyle = "#b08968";
    ctx.fillRect(px + 8, py + 8, TILE_SIZE - 16, TILE_SIZE - 16);
    return;
  }

  if (tile === TILE.DOOR_CLOSED || tile === TILE.LOCKED_DOOR) {
    ctx.fillStyle = tile === TILE.LOCKED_DOOR ? "#d67d3e" : "#e9c46a";
    ctx.fillRect(px, py, TILE_SIZE, TILE_SIZE);
    ctx.fillStyle = "#4a2f21";
    ctx.fillRect(px + 6, py + 2, TILE_SIZE - 12, TILE_SIZE - 4);
    ctx.fillStyle = "#ffe8a1";
    ctx.beginPath();
    ctx.arc(px + TILE_SIZE - 8, py + TILE_SIZE / 2, 2, 0, Math.PI * 2);
    ctx.fill();
    return;
  }

  if (tile === TILE.DOOR_OPEN) {
    ctx.fillStyle = "#90be6d";
    ctx.fillRect(px, py, TILE_SIZE, TILE_SIZE);
    ctx.fillStyle = "#4a2f21";
    ctx.fillRect(px + TILE_SIZE / 2, py + 2, 4, TILE_SIZE - 4);
  }
}

function drawItems() {
  game.items.forEach((item) => {
    if (item.collected) {
      return;
    }
    const pulse = 2 + Math.sin(performance.now() / 250 + item.pulse) * 2;
    const px = item.x * TILE_SIZE + TILE_SIZE / 2;
    const py = item.y * TILE_SIZE + TILE_SIZE / 2;
    ctx.fillStyle = ITEM_DEFS[item.type].color;
    ctx.beginPath();
    ctx.arc(px, py, 8 + pulse * 0.2, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = "rgba(255,255,255,0.9)";
    ctx.font = "12px sans-serif";
    ctx.textAlign = "center";
    ctx.fillText(item.type === "relic" ? "宝" : item.type === "key" ? "鍵" : item.type === "cloak" ? "忍" : "時", px, py + 4);
  });
}

function drawGuardVision(guard) {
  const vision = getVisionSettings();
  const range = vision.range;
  const halfAngle = vision.halfAngle;
  const centerX = guard.x * TILE_SIZE;
  const centerY = guard.y * TILE_SIZE;

  ctx.fillStyle = "rgba(239, 71, 111, 0.18)";
  ctx.beginPath();
  ctx.moveTo(centerX, centerY);

  const steps = 26;
  for (let i = 0; i <= steps; i += 1) {
    const angle = guard.facing - halfAngle + (i / steps) * (halfAngle * 2);
    const point = traceVision(guard.x, guard.y, angle, range);
    ctx.lineTo(point.x * TILE_SIZE, point.y * TILE_SIZE);
  }
  ctx.closePath();
  ctx.fill();
}

function traceVision(startX, startY, angle, range) {
  let distance = 0.3;
  let lastPoint = { x: startX, y: startY };

  while (distance <= range) {
    const sampleX = startX + Math.cos(angle) * distance;
    const sampleY = startY + Math.sin(angle) * distance;
    if (isBlockingTile(getTile(Math.floor(sampleX), Math.floor(sampleY)))) {
      return lastPoint;
    }
    lastPoint = { x: sampleX, y: sampleY };
    distance += 0.18;
  }

  return lastPoint;
}

function drawGuards() {
  game.guards.forEach((guard) => {
    drawGuardVision(guard);
    const px = guard.x * TILE_SIZE;
    const py = guard.y * TILE_SIZE;
    ctx.save();
    ctx.translate(px, py);
    ctx.rotate(guard.facing);
    ctx.fillStyle = "#457b9d";
    ctx.beginPath();
    ctx.arc(0, 0, 10, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = "#e0fbfc";
    ctx.beginPath();
    ctx.moveTo(10, 0);
    ctx.lineTo(-4, -6);
    ctx.lineTo(-4, 6);
    ctx.closePath();
    ctx.fill();
    ctx.restore();
  });
}

function drawPlayer() {
  if (!game.player) {
    return;
  }
  const px = game.player.x * TILE_SIZE;
  const py = game.player.y * TILE_SIZE;
  const facing = DIRECTIONS[game.player.dirIndex];
  ctx.save();
  ctx.translate(px, py);
  ctx.fillStyle = isCloakActive() ? "#b8f2e6" : "#ffd166";
  ctx.beginPath();
  ctx.arc(0, 0, 11, 0, Math.PI * 2);
  ctx.fill();
  ctx.strokeStyle = "#102126";
  ctx.lineWidth = 3;
  ctx.beginPath();
  ctx.moveTo(0, 0);
  ctx.lineTo(facing.x * 14, facing.y * 14);
  ctx.stroke();
  ctx.restore();
}

function drawExitZone() {
  if (!game.exitZone) {
    return;
  }
  const width = (game.exitZone.x2 - game.exitZone.x1 + 1) * TILE_SIZE;
  const height = (game.exitZone.y2 - game.exitZone.y1 + 1) * TILE_SIZE;
  ctx.save();
  ctx.fillStyle = "rgba(6, 214, 160, 0.14)";
  ctx.fillRect(game.exitZone.x1 * TILE_SIZE, game.exitZone.y1 * TILE_SIZE, width, height);
  ctx.strokeStyle = "rgba(6, 214, 160, 0.45)";
  ctx.strokeRect(game.exitZone.x1 * TILE_SIZE + 1, game.exitZone.y1 * TILE_SIZE + 1, width - 2, height - 2);
  ctx.restore();
}

function drawHud() {
  if (!game.player) {
    return;
  }
  ctx.fillStyle = "rgba(0, 0, 0, 0.38)";
  ctx.fillRect(12, 12, 260, 86);
  ctx.fillStyle = "#ffffff";
  ctx.font = "16px sans-serif";
  ctx.textAlign = "left";
  ctx.fillText(`向き: ${DIRECTIONS[game.player.dirIndex].label}`, 24, 36);
  ctx.fillText(`お宝: ${game.player.relics}/${game.requiredRelics}`, 24, 58);
  const stateText = isCloakActive() ? "しのびマント発動中" : isSlowActive() ? "時計発動中" : "通常";
  ctx.fillText(`状態: ${stateText}`, 24, 80);
}

function drawScene() {
  ctx.clearRect(0, 0, canvas.width, canvas.height);

  for (let y = 0; y < ROWS; y += 1) {
    for (let x = 0; x < COLS; x += 1) {
      drawTile(x, y, getTile(x, y));
    }
  }

  drawExitZone();
  drawItems();
  drawGuards();
  drawPlayer();
  drawHud();

  if (game.state === "idle") {
    drawOverlay("スタートボタンで開始");
  }

  if (game.state === "won") {
    drawOverlay("クリア");
  }

  if (game.state === "lost") {
    drawOverlay("ゲームオーバー");
  }
}

function drawOverlay(text) {
  ctx.fillStyle = "rgba(0, 0, 0, 0.5)";
  ctx.fillRect(0, 0, canvas.width, canvas.height);
  ctx.fillStyle = "#ffffff";
  ctx.font = "bold 40px sans-serif";
  ctx.textAlign = "center";
  ctx.fillText(text, canvas.width / 2, canvas.height / 2);
}

function gameLoop(timestamp) {
  if (game.state === "idle") {
    drawScene();
    animationFrameId = 0;
    return;
  }

  if (!lastTime) {
    lastTime = timestamp;
  }

  const deltaTime = Math.min(0.033, (timestamp - lastTime) / 1000);
  lastTime = timestamp;

  if (game.state === "running") {
    updatePlayer(deltaTime);
    updateGuards(deltaTime);
    if (!checkForDetection()) {
      updateScore();
    }
    updateMission();
  }

  drawScene();

  if (game.state === "running") {
    animationFrameId = requestAnimationFrame(gameLoop);
  } else {
    animationFrameId = 0;
  }
}

function handleKeyDown(event) {
  const handledCodes = ["ArrowUp", "ArrowDown", "ArrowLeft", "ArrowRight", "KeyW", "KeyS", "KeyA", "KeyD", "Space"];
  if (handledCodes.includes(event.code)) {
    event.preventDefault();
  }

  if (event.code === "ArrowUp" || event.code === "KeyW") {
    keys.forward = true;
  } else if (event.code === "ArrowDown" || event.code === "KeyS") {
    keys.backward = true;
  } else if (event.code === "ArrowLeft" || event.code === "KeyA") {
    keys.turnLeft = true;
  } else if (event.code === "ArrowRight" || event.code === "KeyD") {
    keys.turnRight = true;
  } else if (event.code === "Space") {
    interact();
  }
}

function handleKeyUp(event) {
  const handledCodes = ["ArrowUp", "ArrowDown", "ArrowLeft", "ArrowRight", "KeyW", "KeyS", "KeyA", "KeyD", "Space"];
  if (handledCodes.includes(event.code)) {
    event.preventDefault();
  }

  if (event.code === "ArrowUp" || event.code === "KeyW") {
    keys.forward = false;
  } else if (event.code === "ArrowDown" || event.code === "KeyS") {
    keys.backward = false;
  } else if (event.code === "ArrowLeft" || event.code === "KeyA") {
    keys.turnLeft = false;
  } else if (event.code === "ArrowRight" || event.code === "KeyD") {
    keys.turnRight = false;
  }
}

function init() {
  game.grid = makeGrid();
  loadBestScore();
  updateStatus("待機中");
  drawScene();

  if (typeof window !== "undefined") {
    window.__moguraDebug = {
      game,
      startGame,
      restartGame,
      interact,
      updateGuards,
      handleKeyDown,
      handleKeyUp,
      getTile,
      getVisionSettings,
      isSlowActive,
      canGuardStandAt,
      collectPathTiles,
      keys,
      setPlayerTile(x, y, dirIndex = game.player ? game.player.dirIndex : 0) {
        if (!game.player) {
          return;
        }
        game.player.x = x + 0.5;
        game.player.y = y + 0.5;
        game.player.dirIndex = dirIndex;
      },
      inspectCurrentLayout,
      sampleLayouts(sampleCount = 30) {
        const reports = [];
        for (let i = 0; i < sampleCount; i += 1) {
          const valid = buildHouseLayout();
          const report = inspectCurrentLayout();
          reports.push({
            index: i + 1,
            valid,
            problems: report.problems
          });
        }
        return reports;
      }
    };
  }
}

startButton.addEventListener("click", startGame);
restartButton.addEventListener("click", restartGame);
window.addEventListener("keydown", handleKeyDown);
window.addEventListener("keyup", handleKeyUp);

init();
