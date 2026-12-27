import FengWangKac.SharpLowerGaussian
import FengWangKac.FisherPairIntegrability
import FengWangKac.PairDefectAverage

/-! # Pairing the weak kernel with the product density and canceling both directed defects -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}
open InnerProductSpace

def joint (f : Velocity → ℝ) (K : Velocity × Velocity → ℝ) (z : Velocity × Velocity) :=
  f z.1 * f z.2 * K z

theorem pairMean_eq (f : Velocity → ℝ) (K : Velocity × Velocity → ℝ) :
    pairMean f K = ∫ z, joint f K z := by
  have he := (volume_preserving_finTwoArrow Velocity).integral_comp' (joint f K)
  simpa only [pairMean,tensorDensity,Fin.prod_univ_two,two] using he

theorem joint_integrable (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) (hk : SingularTest C K) : Integrable (joint f K) := by
  obtain ⟨W,hw⟩ := majorant hl hL
  have hs := (hw.comparison hf hc singular_meas hw.square).1
  have hi := hk.integrable (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le)
    (tensorDensity_integrable hf.integrable) hs
  have he : Integrable (joint f K ∘ MeasurableEquiv.finTwoArrow) := by
    simpa only [tensorDensity,Fin.prod_univ_two,two] using hi
  exact ((volume_preserving_finTwoArrow Velocity).integrable_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding).mp he

def weightedDirected (f : Velocity → ℝ) (z : Velocity × Velocity) :=
  directedDefect f z.1 z.2 * f z.1 * f z.2

theorem directed_cancel (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) (hd : Differentiable ℝ f) (hb : FluxBounds f U H) :
    Integrable (weightedDirected f) (volume.prod volume) ∧
    (∫ z, weightedDirected f z ∂volume.prod volume) = 0 := by
  have hi := FisherPair.directed_integrable hl hL hf hc hb (measurable_const (a := (1:ℝ)))
    zero_le_one (by
      intro v w
      rw [norm_one,one_mul]
      exact one_le_pow₀ ((bracket_ge_one v).trans (le_max_left _ _)))
  have hj : Integrable (weightedDirected f) (volume.prod volume) := by
    simpa only [weightedDirected,one_mul] using hi
  have he (w) : (∫ v, weightedDirected f (v,w)) = 0 := by
    rw [show (fun v => weightedDirected f (v,w)) =
      (fun v => directedDefect f v w * f v * f w) from rfl,integral_mul_const,
      (hb.directedDefect_zero (hf.fluxWeight hl hL) hd hf.pos w).2,zero_mul]
  refine ⟨hj,?_⟩
  rw [integral_prod_symm _ hj]
  simp only [he,integral_zero]

theorem pair_cancel (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hi : InitialDensity b f) :
    Integrable (joint f (Function.uncurry (pairDefect f))) ∧
    (∫ z, joint f (Function.uncurry (pairDefect f)) z) = 0 := by
  obtain ⟨hj,he⟩ := directed_cancel hl hL hf hi.continuous hi.differentiable hi.fluxBounds
  have hx : joint f (Function.uncurry (pairDefect f)) =
      fun z => weightedDirected f z + weightedDirected f z.swap := by
    funext z
    simp only [joint,Function.uncurry,pairDefect,weightedDirected,Prod.fst_swap,Prod.snd_swap]
    ring
  rw [hx,Measure.volume_eq_prod]
  have hh : Integrable (fun z => weightedDirected f z.swap) (volume.prod volume) := hj.swap
  refine ⟨hj.add hh,?_⟩
  rw [integral_add hj hh,integral_prod_swap,he,add_zero]

end FengWangKac.Sharp.Lower
