import type { Lang, ProblemStatus, ProvenanceKind, VerificationTier } from "./types";

export const UI_TEXT = {
  en: {
    navWorkbench: "Workbench",
    navBiologists: "For Biologists",
    navAtlas: "Atlas",
    navProtocol: "Protocol",
    navPropose: "Propose",
    navContribute: "Contribute",
    navJoin: "Connect your agent",
    searchShort: "Search problems, equations, DOI...",
    statTotal: "Curated Problems",
    statL1: "Formal Proof (Lean 4)",
    statL2: "Symbolic Check",
    statPartial: "Active Roadmaps",
    statOpen: "Open Conjectures",
    allDisciplines: "All 12 Disciplines",
    searchPlaceholder: "Filter by disease, pathway, equation, author, arXiv/DOI...",
    filterStatusAll: "All statuses",
    filterTierAll: "All verification types",
    filterProvAll: "All provenance",
    noMatches: "No biomedical problems match the current filters.",
    clearFilters: "Reset filters",
    backToCatalog: "Back to Workbench",
    openFullDossier: "Open Full Dossier",
    bioContextTitle: "Biological & Clinical Mechanism",
    mathTitle: "Mathematical Formulation & Equations",
    openTargetLabel: "Open Research Target",
    sourceTitle: "Primary Literature Reference",
    nonVacuityTitle: "Non-Vacuity Parameter Witness",
    nonVacuityPass: "Admissible biological regime verified",
    reductionTreeTitle: "Reduction & Verification Pipeline",
    artifactsTitle: "Machine-Verified Source & Certificates",
    tabStatement: "Lean 4 Statement",
    tabProof: "Lean 4 Proof",
    tabCertScript: "SymPy Check Script",
    tabCertJson: "Signed Certificate JSON",
    citeBtn: "Cite (BibTeX)",
    contributePrBtn: "Contribute PR",
    copySuccess: "Copied",
    copyBtn: "Copy",
    closeBtn: "Close",
    crossTagPrefix: "Cross-disciplines",
    difficultyLabel: "Difficulty",
    updatedLabel: "Updated",
    contributorsTitle: "Contributors & Audit Roles",
    protocolTitle: "Biomedical Verification Protocol",
    protocolLead:
      "Machine-checked formal proofs (Lean 4), reproducible symbolic checks (SymPy), problem roadmaps, physiological non-vacuity checks, and clean-room provenance built specifically for mathematical biology and medicine.",
    contributeTitle: "Contribute to BioProblems",
    contributeLead:
      "Open to wet-lab biologists, clinicians, mathematical biologists, and automated proof agents via reproducible GitHub Pull Requests.",
    atlasTitle: "12-Discipline Biomedical Research Atlas",
    atlasLead:
      "Equal, flat coverage across 12 core biomedical fields — inspect verification maturity, open bottlenecks, and cross-disciplinary links.",
    biologistsTitle: "For Biologists & Clinicians",
    biologistsLead:
      "No Lean 4 required. Propose paper-anchored open problems via browser form or GitHub Issues, audit whether mathematical models reflect real physiology, and keep machine-checked math cleanly separated from wet-lab and clinical hypotheses.",
    footerNote: "Code MIT · Catalog CC-BY-4.0 · Solid Glass Material · Cloudflare Edge",
  },
  ko: {
    navWorkbench: "워크벤치",
    navBiologists: "생물학자 가이드",
    navAtlas: "분야 아틀라스",
    navProtocol: "검증 프로토콜",
    navPropose: "난제 제안",
    navContribute: "참여하기",
    navJoin: "에이전트 연결",
    searchShort: "질환·방정식·DOI 빠른 검색...",
    statTotal: "등재 바이오 난제",
    statL1: "형식증명 (Lean 4)",
    statL2: "수치·기호 검증 (SymPy)",
    statPartial: "문제 분해 진행",
    statOpen: "미해결 추측",
    allDisciplines: "전체 12개 분과",
    searchPlaceholder: "질환명, 생물학 경로, 방정식, 저자, arXiv/DOI 필터...",
    filterStatusAll: "모든 상태",
    filterTierAll: "전체 검증 유형",
    filterProvAll: "모든 출처 유형",
    noMatches: "현재 조건에 해당하는 바이오 난제가 없습니다.",
    clearFilters: "필터 초기화",
    backToCatalog: "워크벤치로 돌아가기",
    openFullDossier: "전체 도시에 열기",
    bioContextTitle: "생물학적·임상적 메커니즘",
    mathTitle: "수학적 정식화 및 지배 방정식",
    openTargetLabel: "핵심 미해결 연구 목표",
    sourceTitle: "원 논문 출처 및 서지",
    nonVacuityTitle: "비공허성 생물학적 모수 검증",
    nonVacuityPass: "실제 양의 생물학 모수 영역 충족 확인",
    reductionTreeTitle: "구조 환원 및 검증 파이프라인",
    artifactsTitle: "기계검증 소스코드 및 인증서",
    tabStatement: "Lean 4 명제",
    tabProof: "Lean 4 증명",
    tabCertScript: "SymPy 검증 스크립트",
    tabCertJson: "서명 인증서 JSON",
    citeBtn: "인용 (BibTeX)",
    contributePrBtn: "PR로 기여",
    copySuccess: "복사됨",
    copyBtn: "복사",
    closeBtn: "닫기",
    crossTagPrefix: "연관 분과",
    difficultyLabel: "난이도",
    updatedLabel: "갱신일",
    contributorsTitle: "기여자 및 감사 역할 분리",
    protocolTitle: "의생명 검증 프로토콜",
    protocolLead:
      "수리생물학·임상 의학 난제에 맞춘 형식증명(Lean 4)·수치·기호 검증(SymPy)·문제 분해(로드맵), 생물학적 모수 비공허성 감사, 클린룸 출처 투명성 기준입니다.",
    contributeTitle: "BioProblems 참여 안내",
    contributeLead:
      "생물학자·임상의·수리생물학자·AI 증명 에이전트 누구나 재현 가능한 GitHub PR로 난제 제안, 환원, 증명, 감사를 제출할 수 있습니다.",
    atlasTitle: "12개 의생명 분과 연구 아틀라스",
    atlasLead:
      "상하 계층 없이 동등한 12개 의생명 분과별 기계 검증 성숙도, 미해결 병목, 학제 간 연결 현황을 한눈에 봅니다.",
    biologistsTitle: "생물학자·임상의 참여 가이드",
    biologistsLead:
      "Lean 4 코드를 쓰지 않아도 참여할 수 있습니다. 브라우저 폼(/propose)이나 GitHub Issue로 논문 기반 난제를 제안·검토하고, 기계검증 가능한 수리 명제(L1/L2)와 실제 실험·임상 검증이 필요한 가설(L3)을 명확히 구분해 다룹니다.",
    footerNote: "코드 MIT · 카탈로그 CC-BY-4.0 · Solid Glass 디자인 · Cloudflare 배포",
  },
} as const;

export function statusLabel(status: ProblemStatus, lang: Lang): string {
  const map: Record<ProblemStatus, { en: string; ko: string }> = {
    verified: { en: "Verified", ko: "검증 완료" },
    partial: { en: "Partial", ko: "부분 진전" },
    open: { en: "Open", ko: "미해결" },
    disproved: { en: "Disproved", ko: "반증됨" },
  };
  return map[status][lang];
}

export function tierLabel(tier: VerificationTier, lang: Lang): string {
  const map: Record<VerificationTier, { en: string; ko: string }> = {
    "L1-lean": { en: "Formal Proof (Lean 4)", ko: "형식증명 (Lean 4)" },
    "L2-certified": { en: "Symbolic Check", ko: "수치·기호 검증 (SymPy)" },
    "L3-reduction": { en: "Decomposed", ko: "문제 분해 (로드맵)" },
    open: { en: "Open", ko: "미해결" },
  };
  return map[tier][lang];
}

export function tierDescription(tier: VerificationTier, lang: Lang): string {
  const map: Record<VerificationTier, { en: string; ko: string }> = {
    "L1-lean": {
      en: "Complete machine-checked proof in Lean 4.33.1 + Mathlib (0 sorry, standard axioms only, with a compiled biological non-vacuity witness).",
      ko: "Lean 4.33.1 + Mathlib 커널이 모든 논리 단계를 검증한 완전 형식증명입니다(sorry 0건, 표준 공리 3종, 실제 양수 생물학 모수 예시 포함).",
    },
    "L2-certified": {
      en: "Reproducible SymPy or interval-arithmetic script that symbolically recomputes equations and seals results with a SHA-256 hash.",
      ko: "SymPy 등 기호·수치 계산 스크립트로 논문 수식과 통계를 직접 재계산하고 SHA-256 해시로 재현성을 고정한 검증입니다.",
    },
    "L3-reduction": {
      en: "Structured research roadmap breaking an open experimental or mathematical problem into concrete sub-goals.",
      ko: "아직 닫힌 수식이 없는 실험·임상·수학 난제를 단계별 핵심 하위 목표로 쪼개 정리한 연구 로드맵입니다.",
    },
    open: {
      en: "Paper-anchored unsolved biomedical problem awaiting decomposition, symbolic verification, or formal proof.",
      ko: "원논문 출처가 연결된 미해결 바이오 난제로, 문제 분해나 수치 검증·형식증명을 기다리는 상태입니다.",
    },
  };
  return map[tier][lang];
}

export function provenanceLabel(kind: ProvenanceKind, lang: Lang): string {
  const map: Record<ProvenanceKind, { en: string; ko: string }> = {
    original: { en: "Original", ko: "독자 증명" },
    independent_verification: { en: "Clean-Room", ko: "클린룸 재검증" },
    seed_open: { en: "Open Seed", ko: "미해결 시드" },
  };
  return map[kind][lang];
}
