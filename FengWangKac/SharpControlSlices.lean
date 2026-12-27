import FengWangKac.SharpControlFlow
import FengWangKac.SharpControlGaussian

/-! # Uniform classical initial data on all sufficiently early positive slices -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}
variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem classical_slices (a : InitialBounds) :
    ∃ U > (0:ℝ), ∃ G > (0:ℝ), ∃ H > (0:ℝ), ∀ u σ, InitialControl a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∃ τ > (0:ℝ), ∀ t, 0 < t → t ≤ τ → ClassicalData U G H (u t) := by
  obtain ⟨l,hl,L,hL,hp⟩ := uniform_gaussian_control a
  obtain ⟨G,hG,H,hH,hf⟩ := uniform_flux_control a hl hL
  let U := max L l⁻¹
  have hU : 0 < U := hL.trans_le (le_max_left _ _)
  have hU' : U⁻¹ ≤ l := (inv_anti₀ (inv_pos.mpr hl)
    (show l⁻¹ ≤ U from le_max_right _ _)).trans_eq (inv_inv _)
  refine ⟨U,hU,G,hG,H,hH,?_⟩
  intro u σ hi h hs hn
  obtain ⟨τ,hτ,hp'⟩ := hp u σ hi h hs hn
  have hc := controlled_inputs hi h hs hn
  refine ⟨τ,hτ,?_⟩
  intro t ht ht'
  have htG := hp' t ht.le ht'
  have htF := hf u σ hi h hs hn τ hp' t ht ht'
  have hd : Differentiable ℝ (logDensity (u t)) :=
    ((h.space t ht).differentiable (by simp)).log fun v => (htG.pos v).ne'
  refine ⟨⟨htG.pos,htG.mass,hc.momentum_of_initial hi.momentum t ht.le,
    (hc.moment_eq_initial LandauMoment.kinetic t ht.le).trans hi.energy,?_,hd,htF.gradient⟩,
    htF.diff,htF.hessian⟩
  intro v
  refine (htG.pointwise_bounds (h.space t ht).continuous v).2.trans
    (mul_le_mul (le_max_left _ _) (exp_le_exp.mpr ?_) (exp_pos _).le hU.le)
  rw [div_eq_mul_inv,neg_mul,neg_mul,neg_le_neg_iff,mul_comm l]
  exact mul_le_mul_of_nonneg_left hU' (sq_nonneg _)

end FengWangKac.Sharp
