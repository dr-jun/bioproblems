export type Lang = "en" | "ko";

export type ProblemStatus = "open" | "partial" | "verified" | "disproved";
export type VerificationTier = "open" | "L3-reduction" | "L2-certified" | "L1-lean";
export type ProvenanceKind = "original" | "independent_verification" | "seed_open";

export interface ProblemProvenance {
  kind: ProvenanceKind;
  upstream_source?: string;
  upstream_id?: string;
  upstream_url?: string;
  note?: string;
}

export interface SiteConfig {
  name: string;
  domain: string;
  url: string;
  repo: string;
  repoUrl: string;
  tagline: { en: string; ko: string };
  description: { en: string; ko: string };
  license: { code: string; catalog: string };
  cloudflare: {
    pagesProject: string;
    productionBranch: string;
    buildCommand: string;
    buildOutputDir: string;
  };
}

export interface Discipline {
  id: string;
  en: string;
  ko: string;
  accent: string;
  summary_en: string;
  summary_ko: string;
}

export interface ProblemSource {
  citation: string;
  authors: string[];
  year: number;
  doi: string | null;
  arxiv: string | null;
  url: string;
  target_ref: string;
}

export interface ReductionNode {
  id: string;
  parent: string | null;
  label: string;
  label_ko: string;
  status: ProblemStatus;
  tier: VerificationTier;
  artifact: string | null;
  note: string;
}

export interface Contributor {
  handle: string;
  role: string;
}

export interface ProblemRecord {
  id: string;
  title: string;
  title_ko: string;
  discipline: string;
  cross_disciplines?: string[];
  status: ProblemStatus;
  verification_tier: VerificationTier;
  difficulty: number;
  source: ProblemSource;
  biological_context: string;
  biological_context_ko: string;
  mathematical_statement: string;
  equations?: string[];
  open_question: string;
  open_question_ko: string;
  non_vacuity: {
    checked: boolean;
    witness_summary: string;
  };
  artifacts: {
    lean_statement: string | null;
    lean_reductions: string[];
    lean_proofs: string[];
    certificate_script: string | null;
    certificate_json: string | null;
  };
  reduction_tree: ReductionNode[];
  contributors: Contributor[];
  provenance?: ProblemProvenance;
  created_at: string;
  updated_at: string;
}

export interface EmbeddedArtifacts {
  lean_statement_code: string | null;
  lean_proof_codes: { path: string; code: string }[];
  certificate_code: string | null;
  certificate_payload: {
    problem_id: string;
    tier: string;
    tool: string;
    verified: boolean;
    sha256: string;
    checks: Record<string, unknown>[];
  } | null;
}

export interface ProblemDetailRecord extends ProblemRecord {
  embedded_artifacts: EmbeddedArtifacts;
}

export interface ProblemIndexRecord {
  id: string;
  title: string;
  title_ko: string;
  discipline: string;
  cross_disciplines?: string[];
  status: ProblemStatus;
  verification_tier: VerificationTier;
  difficulty: number;
  source: ProblemSource;
  biological_context: string;
  biological_context_ko: string;
  open_question: string;
  open_question_ko: string;
  non_vacuity: {
    checked: boolean;
  };
  provenance?: {
    kind: ProvenanceKind;
  };
  reduction_statuses: ProblemStatus[];
  reduction_count: number;
  has_lean_proof: boolean;
}

export interface DisciplineMatrixRow {
  id: string;
  total: number;
  cross_count: number;
  l1: number;
  l2: number;
  l3: number;
  open: number;
  avg_difficulty: number;
}

export interface CatalogStats {
  total: number;
  by_discipline: Record<string, number>;
  by_status: Record<ProblemStatus, number>;
  by_tier: Record<VerificationTier, number>;
  by_provenance?: Record<ProvenanceKind, number>;
  discipline_matrix?: DisciplineMatrixRow[];
}

export interface CatalogPayload {
  site: SiteConfig;
  built_at: string;
  disciplines: Discipline[];
  stats: CatalogStats;
  problems?: ProblemIndexRecord[];
}

export interface ProblemsPageResponse {
  platform: string;
  domain: string;
  total: number;
  limit: number;
  offset: number;
  has_more: boolean;
  items: ProblemIndexRecord[];
}
