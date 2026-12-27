import FengWangKac.SharpSobolevData
import FengWangKac.SharpSmoothTransportGaussian
import FengWangKac.SharpSmoothTransport

/-! # Existence and uniqueness of the particle solution for weak initial data -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}
open Filter

theorem gaussian_product_solution (hL : 0 < L) (hc : Continuous f) (hp : ∀ v, 0 ≤ f v)
    (hm : (∫ v, f v) = 1) (hg : ∀ v, f v ≤ L * exp (-‖v‖^2/L))
    {n : ℕ} (hn : 0 < n) :
    ∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧ F 0 = tensorDensity f ∧
      UniqueWeakKacFrom F := by
  have hr : RadialInput (tensorDensity (N := n) f) := by
    apply radialInput_product (inv_pos.mpr hL) hL
    · unfold tensorDensity
      fun_prop
    · intro V
      exact Finset.prod_nonneg fun _ _ => hp _
    intro V
    refine Finset.prod_le_prod (fun _ _ => hp _) (fun i _ => (hg (V i)).trans_eq ?_)
    dsimp only
    rw [div_eq_mul_inv,neg_mul,neg_mul,mul_comm _ (L⁻¹)]
  obtain ⟨F,hF,_,he⟩ := hr.realize zero_lt_one (tensorDensity_mass_one hm)
  have h₀ : F 0 = tensorDensity f := by simpa only [one_mul] using he.symm
  refine ⟨F,hF,h₀,?_⟩
  intro P hP hi t ht
  have hx : F 0 =ᵐ[volume] tensorDensity f := EventuallyEq.of_eq h₀
  exact (WeakTransport.of_solution hF hr hx t).unique
    (WeakTransport.of_solution hP hr (hi.symm.trans hx) t) hn ht EventuallyEq.rfl

theorem SobolevData.exists_unique_kac (h : SobolevData L J K f) (hL : 0 < L)
    (hc : Continuous f) {n : ℕ} (hn : 0 < n) :
    ∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧ F 0 = tensorDensity f ∧
      UniqueWeakKacFrom F :=
  gaussian_product_solution hL hc (fun v => (h.pos v).le) h.mass h.gaussian hn

end FengWangKac.Sharp
