// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Synchronous FOUC-preventing theme bootstrap loaded from same-origin ('self') under strict CSP.
try {
  const savedTheme = localStorage.getItem('proof-forest.theme');
  const activeTheme = (savedTheme === 'light' || savedTheme === 'dark') ? savedTheme : 'dark';
  document.documentElement.dataset.theme = activeTheme;
  const meta = document.querySelector('meta[name="color-scheme"]');
  if (meta) meta.content = activeTheme;
} catch {}
