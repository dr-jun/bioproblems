import {
  ArrowRight,
  BookOpen,
  CheckCircle2,
  Cpu,
  ExternalLink,
  FilePlus2,
  FlaskConical,
  GitBranch,
  GitPullRequest,
  Layers,
  Microscope,
  ShieldCheck,
  Stethoscope,
} from "lucide-react";
import type { CatalogStats, Lang, SiteConfig } from "@/types";
import { UI_TEXT } from "@/i18n";
import { Button, ButtonLink } from "./ui/button";
import { ProvenancePill, TierPill } from "./ui/tier-pill";

interface BiologistsGuideViewProps {
  site: SiteConfig;
  stats: CatalogStats;
  lang: Lang;
  onNavigate: (path: string) => void;
}

export function BiologistsGuideView({
  site,
  stats,
  lang,
  onNavigate,
}: BiologistsGuideViewProps) {
  const t = UI_TEXT[lang];
  const l1Count = stats.by_tier["L1-lean"] || 0;
  const l2Count = stats.by_tier["L2-certified"] || 0;
  const l3Count = stats.by_tier["L3-reduction"] || 0;

  const threeSteps = [
    {
      step: "01",
      icon: <BookOpen className="size-4" style={{ color: "var(--brand)" }} />,
      title:
        lang === "ko"
          ? "논문 기반 미해결 질문 또는 모델 선택"
          : "Pick a Paper-Anchored Question or Model",
      desc:
        lang === "ko"
          ? "12개 동등 의생명 분과 어디서든 DOI·PMID·PMCID·arXiv가 확인되는 원논문 속 미해결 질문, 수리 모델 가정, 또는 재검증이 필요한 수식·표를 고릅니다."
          : "Identify an unresolved biological or clinical question, or a published mathematical model (equation, parameter regime, or conjecture) anchored to a verifiable DOI, PMID, PMCID, or arXiv reference across any of the 12 flat disciplines.",
    },
    {
      step: "02",
      icon: <FilePlus2 className="size-4" style={{ color: "var(--tier-l1)" }} />,
      title:
        lang === "ko"
          ? "브라우저 폼(/propose) 또는 GitHub Issue로 제출"
          : "Submit via Browser Form (/propose) or GitHub Issue",
      desc:
        lang === "ko"
          ? "Lean 4나 Git을 설치하지 않아도 됩니다. 브라우저에서 /propose 폼에 생물학적·임상적 맥락과 출처를 입력해 JSON·사전작성 Issue를 만들거나, GitHub Issue로 바로 난제 제안·오류 제보를 남길 수 있습니다."
          : "No Lean 4, Python, or git setup needed. Enter the biological or clinical context, source paper, and open target in the interactive /propose browser form (which generates schema-valid JSON and a pre-filled GitHub Issue), or open a GitHub Issue directly.",
    },
    {
      step: "03",
      icon: <Stethoscope className="size-4" style={{ color: "var(--tier-l3)" }} />,
      title:
        lang === "ko"
          ? "생물학적 충실성·모수 현실성 검토 (Audit)"
          : "Review Biological Faithfulness & Parameter Realism",
      desc:
        lang === "ko"
          ? "수리생물학자나 AI 증명 시스템이 명제를 형식화·검증할 때, 양의 반응속도·생리적 범위·임상 지표 가정이 원논문과 어긋나지 않는지, 실험적으로 검증할 가설이 과장되지 않았는지 검토합니다."
          : "When mathematicians or proof agents formalize equations or write symbolic checks, review whether parameter assumptions (positive rates, physiological bounds, clinical endpoints) faithfully match the source paper and avoid vacuous regimes.",
    },
  ];

  const provenanceItems = [
    {
      kind: "original" as const,
      apiName: "Original Proof",
      desc:
        lang === "ko"
          ? "BioProblems에 최초로 직접 기여된 형식증명(Lean 4), 기호 검증(SymPy), 또는 구조화 문제 분해입니다."
          : "First formal proof, symbolic check, or structured problem decomposition contributed directly to BioProblems.",
    },
    {
      kind: "independent_verification" as const,
      apiName: "Independent Re-Verify",
      desc:
        lang === "ko"
          ? "제3자 증명 코드를 열람·복사하지 않고 수학적 명제만으로 처음부터 독립 재검증한 클린룸(Clean-Room) 증명입니다."
          : "Clean-room re-verification written from scratch from the mathematical statement alone, without copying third-party proof code.",
    },
    {
      kind: "seed_open" as const,
      apiName: "Open Seed",
      desc:
        lang === "ko"
          ? "원논문에 고정된 미해결 의생명 난제로, 생물학적 검토·문제 분해(L3)·기호 검증(L2)·형식화(L1)를 기다리는 상태입니다."
          : "Paper-anchored unsolved biomedical problem open for domain review, wet-lab/clinical decomposition (L3), symbolic checks (L2), or formalization (L1).",
    },
  ];

  return (
    <main className="mx-auto max-w-[1080px] space-y-6 px-4 py-6 sm:px-6">
      {/* Hero */}
      <section className="space-y-3">
        <div className="inline-flex flex-wrap items-center gap-2 font-mono text-[11px] tracking-wider text-muted-foreground uppercase">
          <Microscope className="size-3.5" style={{ color: "var(--brand)" }} />
          <span>
            {lang === "ko"
              ? `실험 생물학자·임상의 참여 가이드 · Lean 4 불필요 · ${stats.total.toLocaleString()}건 실시간 카탈로그`
              : `No Lean 4 Required · ${stats.total.toLocaleString()} Live Paper-Anchored Problems`}
          </span>
        </div>
        <h1 className="text-2xl font-semibold tracking-tight text-foreground sm:text-3xl">
          {t.biologistsTitle}
        </h1>
        <p className="max-w-3xl text-[14px] leading-relaxed text-muted-foreground">
          {t.biologistsLead}
        </p>

        <div className="flex flex-wrap items-center gap-2 pt-1">
          <Button variant="default" onClick={() => onNavigate("/propose")}>
            <FilePlus2 className="size-3.5" />
            <span>
              {lang === "ko"
                ? "브라우저 폼으로 난제 제안 (/propose)"
                : "Propose a Problem (/propose)"}
            </span>
            <ArrowRight className="size-3.5" />
          </Button>
          <ButtonLink
            variant="outline"
            href={`${site.repoUrl}/issues/new`}
            target="_blank"
            rel="noreferrer"
          >
            <GitPullRequest className="size-3.5" />
            <span>
              {lang === "ko" ? "GitHub Issue 열기" : "Open a GitHub Issue"}
            </span>
            <ExternalLink className="size-3" />
          </ButtonLink>
          <Button variant="outline" onClick={() => onNavigate("/")}>
            <Layers className="size-3.5" />
            <span>
              {lang === "ko" ? "워크벤치 탐색" : "Explore Workbench"}
            </span>
          </Button>
        </div>
      </section>

      {/* Section 1: No Lean 4 Required — 3 Steps */}
      <section className="space-y-3">
        <div className="flex flex-wrap items-baseline justify-between gap-2">
          <h2 className="text-[16px] font-semibold tracking-tight text-foreground">
            {lang === "ko"
              ? "1. Lean 4 없이 참여하는 3단계 방법"
              : "1. No Lean 4 Required: 3 Steps to Propose & Review"}
          </h2>
          <span className="font-mono text-[11.5px] text-muted-foreground">
            {lang === "ko"
              ? "코드·터미널·Lean 설치 불필요"
              : "Browser form (/propose) or GitHub Issues"}
          </span>
        </div>

        <div className="grid grid-cols-1 gap-3.5 md:grid-cols-3">
          {threeSteps.map((item) => (
            <div key={item.step} className="bg-card rounded-xl p-5">
              <div className="flex items-center justify-between gap-2">
                <span className="glass-control flex size-8 items-center justify-center rounded-lg">
                  {item.icon}
                </span>
                <span className="font-mono text-[11px] font-medium text-muted-foreground">
                  STEP {item.step}
                </span>
              </div>
              <h3 className="mt-3 text-[14.5px] font-semibold text-foreground">
                {item.title}
              </h3>
              <p className="mt-1.5 text-[13px] leading-relaxed text-muted-foreground">
                {item.desc}
              </p>
            </div>
          ))}
        </div>
      </section>

      {/* Section 2: L1 / L2 / L3 Verification Tiers — Math vs Wet-Lab */}
      <section className="space-y-3">
        <div className="flex flex-wrap items-baseline justify-between gap-2">
          <h2 className="text-[16px] font-semibold tracking-tight text-foreground">
            {lang === "ko"
              ? "2. L1 / L2 / L3 검증 계층 구분: 수리 검증 vs. 실험·임상 검증"
              : "2. L1 / L2 / L3 Verification Tiers: Machine-Checked Math vs. Wet-Lab & Clinical Hypotheses"}
          </h2>
          <button
            type="button"
            onClick={() => onNavigate("/protocol")}
            className="text-[12px] text-link hover:underline cursor-pointer"
          >
            {lang === "ko" ? "전체 검증 프로토콜 보기 →" : "Full Verification Protocol →"}
          </button>
        </div>

        <div className="grid grid-cols-1 gap-3.5 md:grid-cols-3">
          <div className="bg-card flex flex-col rounded-xl p-5">
            <div className="flex items-center justify-between gap-2">
              <TierPill tier="L1-lean" lang={lang} />
              <ShieldCheck className="size-4" style={{ color: "var(--tier-l1)" }} />
            </div>
            <div className="mt-2 font-mono text-[11px] text-muted-foreground">
              L1 · tier=L1-lean · {l1Count.toLocaleString()}{" "}
              {lang === "ko" ? "건" : "records"}
            </div>
            <h3 className="mt-2 text-[14.5px] font-semibold text-foreground">
              {lang === "ko"
                ? "기계검증 가능한 수리·모델 명제 (Lean 4)"
                : "Machine-Verifiable Mathematical & Model Statements (Lean 4)"}
            </h3>
            <p className="mt-1.5 flex-1 text-[13px] leading-relaxed text-muted-foreground">
              {lang === "ko"
                ? "Lean 4.33.1 + Mathlib 커널이 모델 방정식으로부터 정리·안정성·경계가 논리적으로 도출됨을 검증합니다(sorry 0건, 표준 공리 3종, 양의 생물학 모수 비공허성 증인 포함). 모델 내부 논리를 검증하며, 생물학적 실재에 대한 실험 증명을 대체하지 않습니다."
                : "Lean 4.33.1 + Mathlib checks that a model's equations strictly entail the stated theorem (0 sorry, 3 standard axioms, compiled positive-parameter `theorem nonvacuous`). Verifies mathematical deduction inside the model — never claims to replace wet-lab evidence."}
            </p>
          </div>

          <div className="bg-card flex flex-col rounded-xl p-5">
            <div className="flex items-center justify-between gap-2">
              <TierPill tier="L2-certified" lang={lang} />
              <Cpu className="size-4" style={{ color: "var(--tier-l2)" }} />
            </div>
            <div className="mt-2 font-mono text-[11px] text-muted-foreground">
              L2 · tier=L2-certified · {l2Count.toLocaleString()}{" "}
              {lang === "ko" ? "건" : "records"}
            </div>
            <h3 className="mt-2 text-[14.5px] font-semibold text-foreground">
              {lang === "ko"
                ? "재현 가능한 기호·수치 계산 검증 (SymPy)"
                : "Reproducible Symbolic & Numeric Model Checks (SymPy)"}
            </h3>
            <p className="mt-1.5 flex-1 text-[13px] leading-relaxed text-muted-foreground">
              {lang === "ko"
                ? "지연 방정식·분기 해석·논문 수식과 표 재계산처럼 현재 Mathlib 범위 밖인 수리·통계 명제를 결정론적 Python/SymPy 스크립트와 SHA-256 해시 인증서(certificate.json)로 교차 검증합니다."
                : "Deterministic Python/SymPy and interval-arithmetic scripts (`verify.py`) emit SHA-256 hashed `certificate.json` artifacts for high-codimension bifurcations, delay equations, and published equation/table audits."}
            </p>
          </div>

          <div className="bg-card flex flex-col rounded-xl p-5">
            <div className="flex items-center justify-between gap-2">
              <TierPill tier="L3-reduction" lang={lang} />
              <GitBranch className="size-4" style={{ color: "var(--tier-l3)" }} />
            </div>
            <div className="mt-2 font-mono text-[11px] text-muted-foreground">
              L3 · tier=L3-reduction · {l3Count.toLocaleString()}{" "}
              {lang === "ko" ? "건" : "records"}
            </div>
            <h3 className="mt-2 text-[14.5px] font-semibold text-foreground">
              {lang === "ko"
                ? "Wet-lab·임상 검증이 필요한 가설 분리 (L3 환원)"
                : "Wet-Lab & Clinical Hypotheses Separated Explicitly (L3 Reduction)"}
            </h3>
            <p className="mt-1.5 flex-1 text-[13px] leading-relaxed text-muted-foreground">
              {lang === "ko"
                ? "이미 확인된 구조적·수학적 보조정리와 실제 실험실(wet-lab)·코호트·임상시험 검증이 필요한 미해결 생물학 가설을 명시적 환원 트리로 분리해, 수학이 확인할 영역과 실험이 확인할 영역을 혼동하지 않도록 관리합니다."
                : "Explicitly splits already-proved mathematical or structural lemmas from the residual empirical bottleneck — separating what formal verification can settle in silico from hypotheses that require wet-lab assays, biological cohorts, or clinical trials."}
            </p>
          </div>
        </div>

        <div className="glass-panel flex items-start gap-3 rounded-xl p-4">
          <FlaskConical
            className="mt-0.5 size-4 shrink-0"
            style={{ color: "var(--tier-l3)" }}
          />
          <p className="text-[13px] leading-relaxed text-muted-foreground">
            <strong className="font-medium text-foreground">
              {lang === "ko"
                ? "경계 원칙: "
                : "Boundary Principle: "}
            </strong>
            {lang === "ko"
              ? "L1(Lean 4)과 L2(SymPy)는 논문 속 수리·통계 명제의 논리적 정합성을 검증하고 출판 수식 오류를 찾아냅니다. 세포·조직·환자에서 가설이 참인지 검증하는 일은 실험 생물학과 임상 연구의 영역이며, BioProblems는 이를 L3 환원 로드맵과 미해결 시드(open)에 명시적으로 분리해 기록합니다."
              : "L1 (Lean 4) and L2 (SymPy) audit the mathematical consistency of published models and catch derivation or table errors. Establishing empirical truth in cells, tissues, and patients requires wet-lab experiments and clinical studies, which BioProblems tracks explicitly as open bottlenecks in L3 reduction roadmaps and open seeds."}
          </p>
        </div>
      </section>

      {/* Section 3: Open Community Participation, Provenance Badges & Licensing */}
      <section className="grid grid-cols-1 gap-4 lg:grid-cols-2">
        <div className="bg-card space-y-3 rounded-xl p-5">
          <div className="flex items-center gap-2">
            <CheckCircle2 className="size-4" style={{ color: "var(--tier-l1)" }} />
            <h2 className="text-[15px] font-semibold text-foreground">
              {lang === "ko"
                ? "3. 투명한 출처 배지 (Provenance Badges)"
                : "3. Transparent Provenance Badges"}
            </h2>
          </div>
          <p className="text-[13px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "모든 난제 카드는 검증 출처와 독립성 수준을 아래 3가지 배지로 투명하게 구분합니다(세부 원출처는 저장소 NOTICE 참조)."
              : "Every problem record displays an explicit provenance badge showing how its proof or statement originated (see repository `NOTICE` for upstream credits):"}
          </p>

          <div className="space-y-2.5 pt-1">
            {provenanceItems.map((p) => (
              <div
                key={p.kind}
                className="glass-panel rounded-lg p-3 text-[12.5px] leading-relaxed"
              >
                <div className="flex flex-wrap items-center gap-2">
                  <ProvenancePill kind={p.kind} lang={lang} />
                  <span className="font-mono text-[11px] text-foreground/85">
                    {p.apiName}
                  </span>
                </div>
                <p className="mt-1.5 text-muted-foreground">{p.desc}</p>
              </div>
            ))}
          </div>
        </div>

        <div className="bg-card flex flex-col justify-between space-y-4 rounded-xl p-5">
          <div className="space-y-3">
            <div className="flex items-center gap-2">
              <GitPullRequest className="size-4" style={{ color: "var(--brand)" }} />
              <h2 className="text-[15px] font-semibold text-foreground">
                {lang === "ko"
                  ? "개방형 커뮤니티 참여 & 공개 라이선스"
                  : "Open Community Participation & Licensing"}
              </h2>
            </div>

            <ul className="space-y-2.5 text-[13px] leading-relaxed text-muted-foreground">
              <li>
                <strong className="font-medium text-foreground">
                  {lang === "ko" ? "열린 역할 분담: " : "Open contribution roles: "}
                </strong>
                {lang === "ko"
                  ? "실험 생물학자, 임상의, 수리생물학자, AI 검증 에이전트 누구나 브라우저 폼(/propose), GitHub Issue, 또는 Pull Request로 참여할 수 있으며, 기여 역할(curator·auditor·formalizer·prover)이 문제 기록과 GitHub 이력에 공개 귀속됩니다."
                  : "Experimental biologists, clinicians, mathematical biologists, and automated proof agents participate openly via `/propose`, GitHub Issues, or Pull Requests, with public attribution by role (`curator`, `auditor`, `formalizer`, `prover`) in `problems/*.json` and Git history."}
              </li>
              <li>
                <strong className="font-medium text-foreground">
                  {lang === "ko" ? "코드·증명 라이선스 (MIT): " : "Code & proofs (MIT): "}
                </strong>
                {lang === "ko"
                  ? "웹 워크벤치, 검증 스크립트(SymPy), Lean 4 명제·증명 소스코드 전체는 MIT 라이선스(`LICENSE`)로 공개됩니다."
                  : "All source code, Lean 4 statements/proofs, SymPy verification scripts, and web workbench files are published under the MIT License (`LICENSE`)."}
              </li>
              <li>
                <strong className="font-medium text-foreground">
                  {lang === "ko" ? "카탈로그·문서 라이선스 (CC-BY-4.0): " : "Catalog & docs (CC-BY-4.0): "}
                </strong>
                {lang === "ko"
                  ? "큐레이션된 난제 메타데이터와 문서는 CC-BY-4.0으로 공개되며, API 키 없이 `/api/stats`, `/api/problems`, `/api/solved`, `/llms.txt`를 자유롭게 조회할 수 있습니다."
                  : "Curated problem metadata and documentation are published under CC-BY-4.0, with free, no-API-key edge access to `/api/stats`, `/api/problems`, `/api/solved`, and `/llms.txt`."}
              </li>
            </ul>
          </div>

          <div className="flex flex-wrap items-center gap-2 border-t border-border/60 pt-3.5">
            <ButtonLink
              variant="outline"
              size="sm"
              href={`${site.repoUrl}/blob/main/NOTICE`}
              target="_blank"
              rel="noreferrer"
            >
              <span>NOTICE</span>
              <ExternalLink className="size-3" />
            </ButtonLink>
            <ButtonLink
              variant="outline"
              size="sm"
              href={`${site.repoUrl}/blob/main/LICENSE`}
              target="_blank"
              rel="noreferrer"
            >
              <span>MIT LICENSE</span>
              <ExternalLink className="size-3" />
            </ButtonLink>
            <ButtonLink
              variant="outline"
              size="sm"
              href="/api/stats"
              target="_blank"
              rel="noreferrer"
            >
              <span>Live /api/stats</span>
              <ExternalLink className="size-3" />
            </ButtonLink>
            <Button
              variant="outline"
              size="sm"
              onClick={() => onNavigate("/contribute")}
            >
              <span>
                {lang === "ko" ? "PR 개발자 가이드" : "Developer PR Guide"}
              </span>
            </Button>
          </div>
        </div>
      </section>
    </main>
  );
}
