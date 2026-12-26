import FengWangKac.KacProductUniqueness
import FengWangKac.KacReciprocalLaw
import FengWangKac.KacProductComparison

/-!
# Well-posedness for product data

The initial law can be specified up to null sets. The comparison
uses a constructed reference trajectory. There is no a priori
regularity, entropy or density bound on the competing weak solutions.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ}

/-- Uniqueness at the prescribed product law in the full weak class. -/
theorem IsWeakKacSolution.unique_product (hF : IsWeakKacSolution F) (hn : 0 < N)
    (hf : InitialDensity a f) (hi : F 0 =ᵐ[volume] tensorDensity f) :
    UniqueWeakKacFrom F :=
  product_uniqueness_of_reciprocal_ae (fun _ h => h.reciprocal_contraction hn) hf hF hi

theorem IsWeakKacSolution.product_envelope (hF : IsWeakKacSolution F) (hn : 0 < N)
    (hf : InitialDensity a f) (hi : F 0 =ᵐ[volume] tensorDensity f) :
    KacEnvelope F := by
  obtain ⟨G,hG,h₀,C,hC,c,hc,D,hD,d,hd,he⟩ := hf.exists_bounded_kac N
  refine ⟨C,hC,c,hc,D,hD,d,hd,fun t ht => ?_⟩
  filter_upwards [hF.unique_product hn hf hi hG (hi.trans (Filter.EventuallyEq.of_eq h₀.symm))
    t ht,he t ht] with V h h'
  rwa [h]

theorem InitialDensity.exists_unique_weak_kac (hf : InitialDensity a f) (hn : 0 < N) :
    ∃ F : ℝ → Configuration N → ℝ, IsWeakKacSolution F ∧ F 0 = tensorDensity f ∧
      UniqueWeakKacFrom F ∧ KacEnvelope F := by
  obtain ⟨F,hF,h₀,hb⟩ := hf.exists_bounded_kac N
  exact ⟨F,hF,h₀,hF.unique_product hn hf (Filter.EventuallyEq.of_eq h₀),hb⟩

end FengWangKac
