import type { Lang, ProblemStatus, ProvenanceKind, VerificationTier } from "./types";

export const UI_TEXT = {
  en: {
    navCatalog: "Problems",
    navProtocol: "Verification",
    navContribute: "Contribute",
    navApi: "API & Agents",
    heroEyebrow: "Open Biomedical Research Workbench",
    heroSub:
      "Paper-anchored open problems across 12 equal biomedical disciplines — pairing clinical and biological meaning with Lean 4 proofs, symbolic/interval certificates, and reduction trees.",
    statTotal: "Curated Problems",
    statL1: "L1 Lean Verified",
    statL2: "L2 Certified",
    statPartial: "Active Reductions",
    statOpen: "Open Conjectures",
    allDisciplines: "All 12 Disciplines",
    searchPlaceholder: "Search by disease, equation, arXiv/DOI, or keyword...",
    filterStatusAll: "Any status",
    filterTierAll: "Any tier",
    noMatches: "No problems match the current filter.",
    clearFilters: "Reset filters",
    backToCatalog: "All Problems",
    bioContextTitle: "Biological & Clinical Significance",
    mathTitle: "Mathematical Formulation & Open Target",
    openTargetLabel: "Open Question",
    sourceTitle: "Primary Literature Reference",
    nonVacuityTitle: "Non-Vacuity Audit",
    nonVacuityPass: "Non-vacuity witness verified",
    reductionTreeTitle: "Reduction & Verification Tree",
    artifactsTitle: "Machine-Verified Artifacts",
    tabStatement: "Lean 4 Statement",
    tabProof: "Lean 4 Proof",
    tabCertScript: "L2 Certificate Script",
    tabCertJson: "Signed Certificate JSON",
    citeBtn: "Cite (BibTeX)",
    contributePrBtn: "Contribute via PR",
    copySuccess: "Copied",
    copyBtn: "Copy",
    closeBtn: "Close",
    crossTagPrefix: "Also touches:",
    difficultyLabel: "Difficulty",
    updatedLabel: "Updated",
    contributorsTitle: "Contributors & Role Separation",
    protocolTitle: "Verification & Review Protocol",
    protocolLead:
      "Why biomedical mathematics needs tiered verification plus mandatory non-vacuity checks.",
    contributeTitle: "Contribute to BioProblems",
    contributeLead:
      "Open to biologists, clinicians, mathematicians, and automated proof agents via standard GitHub Pull Requests.",
    footerNote: "Code MIT · Catalog CC-BY-4.0 · Deployed on Cloudflare Pages",
  },
  ko: {
    navCatalog: "난제 목록",
    navProtocol: "검증 프로토콜",
    navContribute: "참여하기",
    navApi: "API·에이전트",
    heroEyebrow: "공개 의료·바이오 난제 연구 워크벤치",
    heroSub:
      "12개 동등한 의생명 분과의 논문 기반 미해결 난제를 다룹니다. 생물학적·임상적 의미와 Lean 4 형식증명, 기호·구간 계산 인증, 구조 환원 트리를 한 화면에서 검증합니다.",
    statTotal: "등재 난제",
    statL1: "L1 Lean 검증",
    statL2: "L2 계산 인증",
    statPartial: "부분 환원 진행",
    statOpen: "미해결 추측",
    allDisciplines: "전체 12개 분과",
    searchPlaceholder: "질환명, 방정식, arXiv/DOI, 키워드 검색...",
    filterStatusAll: "모든 상태",
    filterTierAll: "모든 검증 단계",
    noMatches: "현재 필터에 해당하는 난제가 없습니다.",
    clearFilters: "필터 초기화",
    backToCatalog: "전체 난제 목록",
    bioContextTitle: "생물학적·임상적 의미",
    mathTitle: "수학적 정식화 및 미해결 목표",
    openTargetLabel: "핵심 미해결 질문",
    sourceTitle: "원 논문 출처",
    nonVacuityTitle: "비공허성 감사 (Non-Vacuity)",
    nonVacuityPass: "가정 충족 예시(비공허성) 검증 완료",
    reductionTreeTitle: "구조 환원 및 검증 트리",
    artifactsTitle: "기계검증 소스 및 인증서",
    tabStatement: "Lean 4 명제",
    tabProof: "Lean 4 증명",
    tabCertScript: "L2 검증 스크립트",
    tabCertJson: "인증서 JSON",
    citeBtn: "인용 (BibTeX)",
    contributePrBtn: "PR로 기여하기",
    copySuccess: "복사됨",
    copyBtn: "복사",
    closeBtn: "닫기",
    crossTagPrefix: "연관 분과:",
    difficultyLabel: "난이도",
    updatedLabel: "갱신일",
    contributorsTitle: "기여자 및 역할 분리",
    protocolTitle: "검증 및 감사 프로토콜",
    protocolLead:
      "의료·바이오 난제에 3단계 검증 배지와 비공허성 감사가 필수인 이유와 심사 기준입니다.",
    contributeTitle: "BioProblems 참여 안내",
    contributeLead:
      "생물학자·임상의·수학자·AI 증명 에이전트 누구나 GitHub Pull Request로 난제 제안, 부분 환원, 증명, 감사를 제출할 수 있습니다.",
    footerNote: "코드 MIT · 카탈로그 CC-BY-4.0 · Cloudflare Pages 배포",
  },
} as const;

export function statusLabel(status: ProblemStatus, lang: Lang): string {
  const map: Record<ProblemStatus, { en: string; ko: string }> = {
    verified: { en: "Verified", ko: "검증 완료" },
    partial: { en: "Partial Progress", ko: "부분 진전" },
    open: { en: "Open", ko: "미해결" },
    disproved: { en: "Disproved", ko: "반증됨" },
  };
  return map[status][lang];
}

export function tierLabel(tier: VerificationTier, lang: Lang): string {
  const map: Record<VerificationTier, { en: string; ko: string }> = {
    "L1-lean": { en: "L1 · Lean 4", ko: "L1 · Lean 4" },
    "L2-certified": { en: "L2 · Certified", ko: "L2 · 계산인증" },
    "L3-reduction": { en: "L3 · Reduction", ko: "L3 · 구조환원" },
    open: { en: "Open Target", ko: "미해결 대상" },
  };
  return map[tier][lang];
}

export function provenanceLabel(kind: ProvenanceKind, lang: Lang): string {
  const map: Record<ProvenanceKind, { en: string; ko: string }> = {
    original: { en: "Original Proof", ko: "독자 최초 증명" },
    independent_verification: { en: "Independent Re-Verify", ko: "클린룸 독립 재검증" },
    seed_open: { en: "Open Seed", ko: "미해결 시드" },
  };
  return map[kind][lang];
}
