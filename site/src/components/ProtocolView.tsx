import { CheckCircle2, Cpu, GitBranch, ShieldCheck } from "lucide-react";
import type { Lang } from "@/types";
import { UI_TEXT } from "@/i18n";
import { TierPill } from "./ui/tier-pill";

interface ProtocolViewProps {
  lang: Lang;
}

export function ProtocolView({ lang }: ProtocolViewProps) {
  const t = UI_TEXT[lang];

  return (
    <main className="mx-auto max-w-[1080px] space-y-5 px-4 py-6 sm:px-6">
      <div>
        <div className="mb-1.5 inline-flex items-center gap-2 font-mono text-[11px] tracking-wider text-muted-foreground uppercase">
          <span className="size-1.5 rounded-full" style={{ backgroundColor: "var(--brand)" }} />
          {lang === "ko" ? "바이오 특화 검증 표준" : "Biomedical Formalization Standard"}
        </div>
        <h1 className="text-2xl font-semibold tracking-tight text-foreground sm:text-3xl">
          {t.protocolTitle}
        </h1>
        <p className="mt-1.5 max-w-3xl text-[14px] leading-relaxed text-muted-foreground">
          {t.protocolLead}
        </p>
      </div>

      {/* 3-Tier Biomedical Verification Cards */}
      <div className="grid grid-cols-1 gap-3.5 md:grid-cols-3">
        <div className="bg-card rounded-xl p-5">
          <div className="flex items-center justify-between">
            <TierPill tier="L1-lean" lang={lang} />
            <ShieldCheck className="size-4" style={{ color: "var(--tier-l1)" }} />
          </div>
          <h2 className="mt-3 text-[15px] font-semibold text-foreground">
            {lang === "ko" ? "커널 완전 기계증명" : "Kernel-Checked Mathematical Proof"}
          </h2>
          <p className="mt-1.5 text-[13px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "Lean 4.33.1 + Mathlib 컴파일, sorry 0건, 표준 공리 3종(propext, Classical.choice, Quot.sound) 전용, 그리고 명제 파일의 비공허성(theorem nonvacuous) 증명을 CI에서 강제합니다."
              : "Compiled in Lean 4.33.1 + Mathlib with 0 sorry, axioms strictly in {propext, Classical.choice, Quot.sound}, and mandatory compiled `theorem nonvacuous` witness in CI."}
          </p>
          <div className="mt-2.5 font-mono text-[11px] text-muted-foreground/80">
            API: tier=L1-lean
          </div>
        </div>

        <div className="bg-card rounded-xl p-5">
          <div className="flex items-center justify-between">
            <TierPill tier="L2-certified" lang={lang} />
            <Cpu className="size-4" style={{ color: "var(--tier-l2)" }} />
          </div>
          <h2 className="mt-3 text-[15px] font-semibold text-foreground">
            {lang === "ko" ? "재현 가능한 수치·기호 검증" : "Reproducible Symbolic & Numeric Check"}
          </h2>
          <p className="mt-1.5 text-[13px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "지연미분방정식·고차 분기·확률 PDE 등 현재 Mathlib 범위 밖 영역에 대해 SymPy·구간연산 검증 스크립트(verify.py)와 SHA-256 해시 인증서를 매 CI마다 재검증합니다."
              : "For delay PDEs, high-codimension bifurcations, and regimes beyond current Mathlib, deterministic SymPy/interval `verify.py` scripts emit SHA-256 hashed certificates checked in CI."}
          </p>
          <div className="mt-2.5 font-mono text-[11px] text-muted-foreground/80">
            API: tier=L2-certified
          </div>
        </div>

        <div className="bg-card rounded-xl p-5">
          <div className="flex items-center justify-between">
            <TierPill tier="L3-reduction" lang={lang} />
            <GitBranch className="size-4" style={{ color: "var(--tier-l3)" }} />
          </div>
          <h2 className="mt-3 text-[15px] font-semibold text-foreground">
            {lang === "ko" ? "단계별 문제 분해 (로드맵)" : "Structured Problem Decomposition"}
          </h2>
          <p className="mt-1.5 text-[13px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "거대한 미해결 의생명 난제를 이미 검증된 생물학·수학 보조정리와 정확한 잔여 핵심 병목으로 분해해, 생물학자와 수학자가 부분 진전을 추적하게 합니다."
              : "Decomposes open biomedical conjectures into already-verified structural lemmas and the exact residual research bottleneck, enabling transparent incremental progress."}
          </p>
          <div className="mt-2.5 font-mono text-[11px] text-muted-foreground/80">
            API: tier=L3-reduction
          </div>
        </div>
      </div>

      {/* Core Biomedical Safeguards */}
      <div className="grid grid-cols-1 gap-4 lg:grid-cols-2">
        <section className="glass-panel rounded-xl p-5">
          <div className="mb-2 flex items-center gap-2 text-[14px] font-semibold text-foreground">
            <CheckCircle2 className="size-4" style={{ color: "var(--tier-l1)" }} />
            <span>
              {lang === "ko"
                ? "1. 생물학적 비공허성 및 명제 축소 방지"
                : "1. Physiological Non-Vacuity & Zero Formalization Drift"}
            </span>
          </div>
          <p className="text-[13px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "수리생물학 형식화의 가장 큰 위험은 양의 농도·전파율·확산계수 같은 생물학적 조건을 만족하는 해가 아예 없는 공허한 명제를 증명하거나, 원 논문의 어려운 가정을 몰래 약화하는 것입니다. BioProblems는 모든 Lean 4 형식증명 명제에 실제 양의 생물학 모수 예시를 구성하는 `theorem nonvacuous`를 필수 관문으로 두고, 모든 항목을 원 논문 식·추측 번호에 고정합니다."
              : "The primary failure mode of formal benchmarks is proving a vacuous claim with unsatisfiable hypotheses or silently weakening the source paper's conjecture. BioProblems mandates a compiled `theorem nonvacuous` witness exhibiting admissible positive biological parameters on every Lean 4 formal statement and pins each record to an explicit paper equation or conjecture."}
          </p>
        </section>

        <section className="glass-panel rounded-xl p-5">
          <div className="mb-2 flex items-center gap-2 text-[14px] font-semibold text-foreground">
            <CheckCircle2 className="size-4" style={{ color: "var(--brand)" }} />
            <span>
              {lang === "ko"
                ? "2. 12개 동등 평면 의생명 분과 (Equal-12)"
                : "2. Twelve Flat, Equal Biomedical Disciplines"}
            </span>
          </div>
          <p className="text-[13px] leading-relaxed text-muted-foreground">
            {lang === "ko"
              ? "상하 계층이나 특정 소수 분야 편중 없이 1단어로 정의된 12개 동등 분과(종양·줄기세포·약리·뇌과학·생화학·유전체·발달·면역·생리·임상·역학·진화) 중 핵심 메커니즘 1개를 주분류로 부여하고, 교차 연구는 `cross_disciplines`로 연결합니다."
              : "Every entry belongs to exactly one primary field among 12 flat, equal-granularity single-word biomedical disciplines (Oncology, Stem Cells, Pharmacology, Neuroscience, Biochemistry, Genomics, Development, Immunology, Physiology, Clinical, Epidemiology, Evolution), with interdisciplinary connections linked via `cross_disciplines`."}
          </p>
        </section>
      </div>

      <section className="glass-panel rounded-xl p-5">
        <h2 className="text-[14px] font-semibold text-foreground">
          {lang === "ko"
            ? "3. 출처 투명성 및 클린룸 독립 재검증 원칙"
            : "3. Transparent Provenance & Clean-Room Independent Re-Verification"}
        </h2>
        <p className="mt-1.5 text-[13px] leading-relaxed text-muted-foreground">
          {lang === "ko"
            ? "모든 난제는 독자 최초 증명(Original), 제3자 증명 코드를 열람·복사하지 않고 명제만으로 처음부터 새로 증명한 클린룸 독립 재검증(Clean-Room), 그리고 미해결 시드(Open Seed)로 구분해 표기합니다. 제3자 증명 코드는 일절 복사하지 않으며, 외부 Apache-2.0 시드 명제와 Solid Glass MIT 디자인 시스템은 모두 `NOTICE`에 원출처를 명시합니다."
            : "Every record explicitly distinguishes Original Proofs, Clean-Room Independent Re-Verifications (written from scratch from the mathematical statement without inspecting or copying any third-party proof code), and Open Seeds. Zero third-party proof files are copied, and all Apache-2.0 statement seeds and Solid Glass MIT UI components are credited in `NOTICE`."}
        </p>
      </section>
    </main>
  );
}
