import FengWangKac.LandauStageCoupled

/-! # Uniform Hessian ratio estimates on the restricted trajectory -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

variable {l I G : ℝ}

theorem positive_hessian_ratio_on_intervals (hl : 0 < l) (hL : 0 < L)
    (hG : 0 ≤ G) (hI : 0 ≤ I) :
    ∃ K > (0 : ℝ), ∀ T u σ, Flow T u σ →
      HessianRatioTrace u I →
      (∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      ∀ t, 0 < t → t ≤ T → ∀ v, hessianRatio (u t) v / bracket v ^ 4 ≤ K := by
  obtain ⟨A,hA,c,hc,P,hP,hs⟩ := localized_score_of_gaussian hl hL hG
  obtain ⟨Q,hQ,hr⟩ := localized_hessian_of_gaussian hl hL hG
  obtain ⟨D,hD,hw,hcut⟩ := exists_weightedCutoff hA hG
  let C := Q + 9 * D 2
  let E := (P + 9 * D 1) * (G ^ 2 + 1) + c / 2 * G ^ 4
  let b := c / 4
  have hC : 0 < C := add_pos hQ (mul_pos (by norm_num) (hD 2))
  have hb : 0 < b := by unfold b; positivity
  have hE : 0 < E := by have := hD 1; unfold E; positivity
  let K := max I (C + (C+1)/b * E) + (C+1)/b * G^2
  have hK : 0 < K := add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le (by positivity : 0 < C + (C+1)/b * E) (le_max_right _ _)) (by positivity)
  refine ⟨K,hK,?_⟩
  intro T u σ h htrace hg hgrad S hS hST v
  obtain ⟨χ,hχ,hk,hχb,hv,hχe⟩ := hcut v
  have hlow (t) (ht : 0 < t) (htS : t ≤ S) := hs T u σ h t ht (htS.trans hST)
    (hg t ht.le (htS.trans hST)) (hgrad t ht.le (htS.trans hST))
  refine coupled_hessian_of_trace (T := S) (D := E) h htrace
    (fun t ht hts => hgrad t ht.le (hts.trans hST)) hC.le hb hI hχ hk hχb ?_ ?_ hS v hv
  · intro t ht htS x hx
    have he : 0 ≤ hessianEnergy (σ t x) (u t) x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn := div_nonneg (mul_nonneg (weightedCutoff_pos 2 hx).le he) zero_le_two
    exact (hr T u σ h t ht (htS.trans hST) (hg t ht.le (htS.trans hST))
      (hgrad t ht.le (htS.trans hST)) x χ A (D 2)
      hχ hx (hχb x).2 (hD 2).le (hχe 2) (hlow t ht htS x).1).trans
      (add_le_of_nonpos_left (neg_nonpos.mpr hn))
  · intro t ht htS x
    exact (hlow t ht htS x).2 (D 1) (hD 1).le (hw 1)

end Stage

end Landau

end FengWangKac
