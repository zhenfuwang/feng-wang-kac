import FengWangKac.BoltzmannHSEwWork

/-! # Testing cutoff first variations with the fourth-order velocity weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}

variable {φ : Velocity → Velocity} {ψ : Velocity → ℝ}

theorem weighted_testing_int (h : Test φ ψ K) (hf : Datum f C a L)
    (hc : b.Cutoff) (hγ : VerySoft γ) :
    Integrable (fun x => weight (before x).1 * testing γ f φ ψ x) (full b γ).law := by
  have hr := responseCost_nonneg hf.slice.logControl.nonneg γ C
  have hk := h.nonneg
  have hm := (weight_continuous.measurable.comp measurable_fst.fst).mul
    (testing_measurable hf γ h.vector h.scalar)
  refine cutoff_integrable (m₀ := 4) hc hf.decay hγ hm
    (by positivity : 0 ≤ (responseCost γ C L + 2*C^2)*K) ?_
  intro x
  have hw : weight x.1.1 ≤ pairSize x.1 ^ 2 :=
    pow_le_pow_left₀ (linearEnergy_pos _).le (pairSize_left x.1) 2
  rw [abs_mul,abs_of_pos (weight_pos _)]
  refine (mul_le_mul hw (h.bound hf.slice γ x) (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

theorem weighted_variation_int (hf : Datum f C a L) (hc : b.Cutoff) (hγ : VerySoft γ) :
    Integrable (fun x => weight (before x).1 * variation γ f x) (full b γ).law := by
  rw [variation_eq]
  exact weighted_testing_int (information_test hf) hf hc hγ

theorem nested_weight (W : Rate) (P : Event → ℝ) (v : Velocity) :
    nested W (fun x => weight (before x).1 * P x) v = weight v * nested W P v := by
  unfold nested
  simp only [before]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  ring

theorem weighted_action (h : Test φ ψ K) (hf : Datum f C a L) (hb : b.Folded)
    (hc : b.Cutoff) (hγ : VerySoft γ) :
    Integrable (fun v => weight v * action φ ψ (Q (full b γ) f f) v) ∧
    (∫ v, weight v * action φ ψ (Q (full b γ) f f) v) =
      ∫ x, weight (before x).1 * testing γ f φ ψ x ∂(full b γ).law := by
  have hi := weighted_testing_int h hf hc hγ
  have hm := testing_measurable hf γ h.vector h.scalar
  have hg := (law_criterion _ _).mp (h.integrable hf hc hγ)
  have he : nested (full b γ) (fun x => weight (before x).1 * testing γ f φ ψ x) =ᵐ[volume]
      fun v => weight v * action φ ψ (Q (full b γ) f f) v := by
    filter_upwards [hg.prod_right_ae] with v hv
    have hu := (impact_integrable b γ v (section_measurable hm v)).mpr hv
    have hh := impact_integral b γ v (section_measurable hm v)
    rw [integral_prod_symm _ hu] at hh
    rw [nested_weight]
    exact congrArg (weight v * ·)
      (((integral_prod _ hv).symm.trans hh.symm).trans (testing_angle hf hb hc hγ v φ ψ))
  exact ⟨(nested_int hi).congr he,(integral_congr_ae he.symm).trans (integral_nested hi)⟩

end FengWangKac.Boltzmann.Fisher.Weighted
