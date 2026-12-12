function decide({self, enemies}) {
  if (!enemies.length) return {};
  const distance = tank => Math.hypot(tank.x - self.x, tank.y - self.y);
  const target = enemies.reduce((a, b) => distance(a) < distance(b) ? a : b);
  const wrap = a => Math.atan2(Math.sin(a), Math.cos(a));
  const aim = Math.atan2(target.y - self.y, target.x - self.x);
  const turn = wrap(aim - self.heading);
  return {
    move: Math.abs(turn) < 0.7 ? 1 : 0,
    turn: turn / 0.17,
    aim,
    fire: Math.abs(wrap(aim - self.aim)) < 0.18,
  };
}
