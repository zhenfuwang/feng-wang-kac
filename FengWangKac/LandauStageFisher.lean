import FengWangKac.LandauStageFisherContinuity

/-! # Fisher monotonicity independent of the density threshold -/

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

namespace Run
variable (W : Run Z S)

theorem fisher_pair (ht : t ∈ Ioo 0 S) :
    (∫ p, fisherPair (W.u t) p) ≤ 0 ∧
    HasDerivAt (fun s => ∫ v, ‖logGradient (W.u s) v‖ ^ 2 * W.u s v)
      ((∫ p, fisherPair (W.u t) p) / 2) t := by
  obtain ⟨d,hd,L,hL,_,_,hb⟩ := W.bounds
  obtain ⟨hp,hf,hg⟩ := hb t (Ioo_subset_Icc_self ht)
  have hc := W.flow.space t ht.1
  refine ⟨fisherPair_nonpos (W.flow.regular t ht.1) hp.pos
    (FisherPair.pair_integrable hd hL hp hc.continuous hf)
    (hf.landau_entropy_ibp hp hd hL hg).1,?_⟩
  rw [FisherPair.integral hd hL hp hc hf,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact W.fisher_derivative ht

theorem fisher_antitone :
    AntitoneOn (fun t => ∫ v, ‖logGradient (W.u t) v‖ ^ 2 * W.u t v) (Icc 0 S) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) W.fisher_continuous
    (f' := fun t => (∫ p, fisherPair (W.u t) p) / 2) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (W.fisher_pair ht).2.hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact div_nonpos_of_nonpos_of_nonneg (W.fisher_pair ht).1 (by norm_num)

theorem fisher (ht : t ∈ Icc 0 S) :
    (∫ v, ‖logGradient (W.u t) v‖ ^ 2 * W.u t v) ≤ a.I₀ :=
  (W.fisher_antitone (left_mem_Icc.mpr W.flow.horizon.le) ht ht.1).trans_eq W.density.fisher

end Run

end Stage

end Landau

end FengWangKac
