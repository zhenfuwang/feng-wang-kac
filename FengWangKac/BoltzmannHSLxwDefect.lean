import FengWangKac.BoltzmannHSLxvScalars

/-! # Total variation defects after a small charge for compactness -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

theorem tv_pair (hf : Density f) (hg : Density g) : velocityL1 f g ≤ 2 := by
  rw [velocityL1]
  refine (integral_mono (hf.integrable.sub hg.integrable).abs
    (hf.integrable.add hg.integrable) (fun v => ?_)).trans ?_
  · refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (hf.nonneg _),abs_of_nonneg (hg.nonneg _)]
    rfl
  rw [integral_add' hf.integrable hg.integrable,hf.mass,hg.mass]
  norm_num

def excess (ε : ℝ) (a b : Control) :=
  max 0 (velocityL1 a.f b.f - ε*(a.cost+b.cost))

theorem excess_le (hε : 0 < ε) (a b : Control) : excess ε a b ≤ 2 := by
  exact max_le zero_le_two ((sub_le_self _
    (mul_nonneg hε.le (add_nonneg a.nonneg b.nonneg))).trans
    (tv_pair a.site.density b.site.density))

theorem CompleteList.excess_zero (hP : CompleteList P₁) (hε : 0 < ε)
    (hc : ∀ i, CauchySeq (fun n => scalar (P₁ i).ψ (A n).f)) :
    Tendsto (fun nm : ℕ × ℕ => excess ε (A nm.1) (A nm.2)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨m,r,hr,hh⟩ := hP.detect (2/ε) (half_pos hδ)
  choose N hN using fun i => Metric.cauchySeq_iff.mp (hc i) _ hr
  let K := (Finset.range (m+1)).sup N
  filter_upwards [eventually_ge_atTop (K,K)] with p hp
  rw [Real.dist_eq,sub_zero,excess,abs_of_nonneg (le_max_left (0:ℝ) _)]
  let a := A p.1
  let d := A p.2
  refine max_lt_iff.mpr ⟨hδ,?_⟩
  by_cases hs : 2/ε ≤ a.cost + d.cost
  · have hu := (div_le_iff₀ hε).mp hs
    change velocityL1 a.f d.f - ε*(a.cost+d.cost) < _
    linarith [tv_pair a.site.density d.site.density]
  have hl : a.cost + d.cost ≤ 2/ε := le_of_not_ge hs
  have ht := hh a d ((le_add_of_nonneg_right d.nonneg).trans hl)
    ((le_add_of_nonneg_left a.nonneg).trans hl)
  refine (sub_le_self _ (mul_nonneg hε.le (add_nonneg a.nonneg d.nonneg))).trans_lt
    ((ht ?_).trans_lt (half_lt_self hδ))
  intro i hi
  have hi' : N i ≤ K := Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [← dist_eq_norm]
  exact (hN i _ (hi'.trans hp.1) _ (hi'.trans hp.2)).le

end Transport
end FengWangKac.Boltzmann
