-- BioProblems (bioproblems.org) Cloudflare D1 Edge Database Schema
-- Scales cleanly from 12,325 to 100,000+ paper-anchored biomedical problems with FTS5 search.

CREATE TABLE IF NOT EXISTS meta (
  key TEXT PRIMARY KEY,
  value TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS problems (
  id TEXT PRIMARY KEY,
  title TEXT NOT NULL,
  title_ko TEXT NOT NULL,
  discipline TEXT NOT NULL,
  cross_disciplines TEXT NOT NULL DEFAULT '[]',
  status TEXT NOT NULL,
  verification_tier TEXT NOT NULL,
  provenance_kind TEXT NOT NULL DEFAULT 'original',
  difficulty INTEGER NOT NULL,
  year INTEGER NOT NULL,
  doi TEXT,
  arxiv TEXT,
  url TEXT NOT NULL,
  target_ref TEXT NOT NULL DEFAULT '',
  citation TEXT NOT NULL DEFAULT '',
  authors TEXT NOT NULL DEFAULT '[]',
  biological_context TEXT NOT NULL,
  biological_context_ko TEXT NOT NULL DEFAULT '',
  open_question TEXT NOT NULL DEFAULT '',
  open_question_ko TEXT NOT NULL DEFAULT '',
  non_vacuity_checked INTEGER NOT NULL DEFAULT 0,
  reduction_statuses TEXT NOT NULL DEFAULT '["open"]',
  reduction_count INTEGER NOT NULL DEFAULT 1,
  has_lean_proof INTEGER NOT NULL DEFAULT 0,
  tier_rank INTEGER NOT NULL DEFAULT 3,
  status_rank INTEGER NOT NULL DEFAULT 3,
  detail_json TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS problem_cross_disciplines (
  discipline TEXT NOT NULL,
  problem_id TEXT NOT NULL,
  PRIMARY KEY (discipline, problem_id)
);

-- Indexes for fast edge sorting & filtering across 12,325–100,000+ rows
CREATE INDEX IF NOT EXISTS idx_problems_tier_order
  ON problems (tier_rank, status_rank, difficulty DESC, year DESC, id);

CREATE INDEX IF NOT EXISTS idx_problems_disc_order
  ON problems (discipline, tier_rank, status_rank, difficulty DESC, year DESC, id);

CREATE INDEX IF NOT EXISTS idx_problems_tier_filter
  ON problems (verification_tier, status_rank, difficulty DESC, id);

CREATE INDEX IF NOT EXISTS idx_problems_status_filter
  ON problems (status, tier_rank, difficulty DESC, id);

CREATE INDEX IF NOT EXISTS idx_problems_prov_filter
  ON problems (provenance_kind, tier_rank, difficulty DESC, id);

CREATE INDEX IF NOT EXISTS idx_problems_diff_order
  ON problems (difficulty DESC, year DESC, id);

CREATE INDEX IF NOT EXISTS idx_problems_year_order
  ON problems (year DESC, difficulty DESC, id);

CREATE INDEX IF NOT EXISTS idx_problems_title_order
  ON problems (title COLLATE NOCASE, id);

CREATE INDEX IF NOT EXISTS idx_cross_disc_lookup
  ON problem_cross_disciplines (discipline, problem_id);

-- SQLite FTS5 full-text search index (rebuilt cleanly on sync)
CREATE VIRTUAL TABLE IF NOT EXISTS problems_fts USING fts5(
  id UNINDEXED,
  title,
  title_ko,
  biological_context,
  open_question,
  citation,
  doi,
  arxiv,
  discipline,
  tokenize='unicode61'
);
