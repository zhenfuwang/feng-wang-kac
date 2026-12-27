import FengWangKac.BoltzmannDynamicScale

/-! # Failure of integrated large-change bounds along the conditioned cutoff flows -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Dynamic
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J J' : ℝ → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}

open Matching.Tilt

def CutViolation (h : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ times : ℕ → ℝ, Tendsto times atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, times n ∈ Ioc 0 T ∧ times n ≤ (n:ℝ)^((-5:ℝ)/6) ∧
      ∀ hn : 2 ≤ n, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k : Fin n,
        let X := cutPath h.initial.datum hn hb hγ ε
        Violation n (times n) (cubic d n) (scaleAlong X u)
          (termAlong (largeCut b γ ε) X u k)

theorem cut_violation (h : LogSolution b γ u T c C a A L)
    (hd : Data (velocityLaw (u 0))) (ht : 0 < T)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    CutViolation h hb.folded hγ := by
  have hg := h.initial.bounds
  obtain ⟨P,hP,hp⟩ := centered_price hg.lower_pos hg.upper_pos hg.decay
    h.initial.logControl.nonneg hγ hb (tailLevel_pos hg.upper_pos hg.decay).le
  obtain ⟨d,hd',times,hpos,hl,hy⟩ := (log_start h hb.folded hγ ht).lower h.initial hd hb hγ
  have hB : 0 ≤ P+1 := by positivity
  refine ⟨d/4,by positivity,times,hl,?_⟩
  filter_upwards [hy,hl.eventually (Iic_mem_nhds ht),
    short_scales hd' hB (tailError c C a A)] with n hn htn hs
  have hw : times n ∈ Ioc 0 T := ⟨hpos n,htn⟩
  refine ⟨hw,hn.1,?_⟩
  intro hn'
  have he := conditioned_lower h hn' hb.folded hγ (Ioc_subset_Icc_self hw)
    (hn.2.2 hn') hs.2.1
  filter_upwards [he,accurate_cuts h.initial hb.folded hγ hn'] with ε hε ha k
  apply (cut_balance h hp hn' hb hγ ha.1 ha.2 k).maximum hw hB hs.1 (hs.2.2 _ hn.1)
  rw [← mul_div_assoc]
  exact hε

end Packets.Dynamic

end FengWangKac.Boltzmann
