// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Fast 2D R-Tree Spatial Index (STR-style bulk loading)
// Enables O(log N + K) viewport culling and pointer hit-testing for thousands of proof nodes.

export class SpatialRTree {
  constructor(maxEntries = 16) {
    this.maxEntries = maxEntries;
    this.root = this._emptyNode(true);
    this.size = 0;
  }

  _emptyNode(leaf) {
    return {
      children: [],
      leaf,
      minX: Infinity,
      minY: Infinity,
      maxX: -Infinity,
      maxY: -Infinity,
    };
  }

  clear() {
    this.root = this._emptyNode(true);
    this.size = 0;
  }

  // Bulk-loads items of shape { minX, minY, maxX, maxY, kind, priority, ref }
  load(items) {
    this.clear();
    if (!items || items.length === 0) return;
    this.size = items.length;

    if (items.length <= this.maxEntries) {
      this.root = this._emptyNode(true);
      this.root.children = items.slice();
      this._calcBBox(this.root);
      return;
    }

    this.root = this._buildSTR(items.slice(), true);
  }

  _buildSTR(items, isLeafLevel) {
    const count = items.length;
    if (count <= this.maxEntries) {
      const node = this._emptyNode(isLeafLevel);
      node.children = items;
      this._calcBBox(node);
      return node;
    }

    const numSlices = Math.ceil(Math.sqrt(count / this.maxEntries));
    const sliceCapacity = numSlices * this.maxEntries;

    items.sort((a, b) => (a.minX + a.maxX) - (b.minX + b.maxX));

    const parentItems = [];
    for (let i = 0; i < count; i += sliceCapacity) {
      const slice = items.slice(i, i + sliceCapacity);
      slice.sort((a, b) => (a.minY + a.maxY) - (b.minY + b.maxY));

      for (let j = 0; j < slice.length; j += this.maxEntries) {
        const group = slice.slice(j, j + this.maxEntries);
        const packNode = this._emptyNode(isLeafLevel);
        packNode.children = group;
        this._calcBBox(packNode);
        parentItems.push(packNode);
      }
    }

    return this._buildSTR(parentItems, false);
  }

  _calcBBox(node) {
    let minX = Infinity;
    let minY = Infinity;
    let maxX = -Infinity;
    let maxY = -Infinity;
    for (let i = 0; i < node.children.length; i++) {
      const c = node.children[i];
      if (c.minX < minX) minX = c.minX;
      if (c.minY < minY) minY = c.minY;
      if (c.maxX > maxX) maxX = c.maxX;
      if (c.maxY > maxY) maxY = c.maxY;
    }
    node.minX = minX;
    node.minY = minY;
    node.maxX = maxX;
    node.maxY = maxY;
  }

  // Returns all items overlapping { minX, minY, maxX, maxY }
  search(bbox, out = []) {
    if (this.size === 0 || !intersects(bbox, this.root)) return out;
    const stack = [this.root];
    while (stack.length > 0) {
      const node = stack.pop();
      const children = node.children;
      for (let i = 0; i < children.length; i++) {
        const c = children[i];
        if (intersects(bbox, c)) {
          if (node.leaf) {
            out.push(c);
          } else {
            stack.push(c);
          }
        }
      }
    }
    return out;
  }

  // Hit-test world coordinates (wx, wy), returning highest-priority item
  hitTest(wx, wy, predicate = null) {
    if (this.size === 0) return null;
    const ptBox = { minX: wx, minY: wy, maxX: wx, maxY: wy };
    if (!intersects(ptBox, this.root)) return null;

    let best = null;
    const stack = [this.root];
    while (stack.length > 0) {
      const node = stack.pop();
      const children = node.children;
      for (let i = 0; i < children.length; i++) {
        const c = children[i];
        if (wx >= c.minX && wx <= c.maxX && wy >= c.minY && wy <= c.maxY) {
          if (node.leaf) {
            if (!predicate || predicate(c)) {
              if (!best || (c.priority || 0) >= (best.priority || 0)) {
                best = c;
              }
            }
          } else {
            stack.push(c);
          }
        }
      }
    }
    return best;
  }
}

function intersects(a, b) {
  return b.minX <= a.maxX && b.minY <= a.maxY && b.maxX >= a.minX && b.maxY >= a.minY;
}
