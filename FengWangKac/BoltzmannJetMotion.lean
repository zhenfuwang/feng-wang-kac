import FengWangKac.BoltzmannCollisionEstimate

/-! # Pointwise coercivity of the principal collision motion on the derivative energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

def principalRate (ρ : Measure ℝ) (γ a : ℝ) (h : Velocity → ℝ) (v : Velocity) :=
  ∑ I ∈ wordsThrough 3, 2 * partialD I h v * principalMotion ρ γ a h I v

def jetMotion (a : ℝ) (h : Velocity → ℝ) (v : Velocity) (x : Spin) (s : ℝ) :=
  ∑ I ∈ wordsThrough 3, 2 * partialD I h v *
    motion (thermal a 0) (partialD I h) h v s x

theorem jetMotion_eq (a : ℝ) (h : Velocity → ℝ) (v : Velocity) (x : Spin) (s : ℝ) :
    jetMotion a h v x s = thermal a 0 (partner v x) * h (partner v x - kick s x) *
      (jetEnergy h (v+kick s x) - jetEnergy h v - jetArc h v x s) := by
  unfold jetMotion jetEnergy jetArc jetGap
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  unfold motion
  ring

theorem Cubic.motion_ineq (hc : Cubic h m L) (hM : MaxwellBounds a Λ)
    (he : ∀ w, jetEnergy h w ≤ R) (v : Velocity) (x : Spin) (s : ℝ) :
    jetMotion a h v x s + arcDissipation a m h v x s ≤
      Λ*L*(R-jetEnergy h v) * spinMajor a v x := by
  let w := partner v x
  let y := w-kick s x
  have hp := (thermal_density hM.base.temperature 0).pos w
  have hq := hc.profile_pos y
  have hb : thermal a 0 w ≤ Λ*spinMajor a v x := by
    have ht := factor_weight hM.base v x (spinWeight_one x)
    rwa [mul_one,abs_of_pos hp] at ht
  have hm : h y ≤ L := (le_abs_self _).trans (hc.bound [] (by simp) y)
  have hd := mul_le_mul_of_nonneg_left (hc.lower y) hp.le
  have hg : 0 ≤ jetArc h v x s := jetGap_nonneg _ _ _
  have hh := mul_le_mul_of_nonneg_right hd hg
  have hu := mul_le_mul_of_nonneg_left (he (v+kick s x)) (mul_pos hp hq).le
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul hb hm hq.le (hp.le.trans hb))
    (sub_nonneg.mpr (he v))
  rw [jetMotion_eq,arcDissipation]
  change thermal a 0 w * h y * _ + m * thermal a 0 w * _ ≤ _
  linarith only [hh,hu,hv]

def jetFrequency (ρ : Measure ℝ) (γ a Λ L : ℝ) := Λ*L*(ρ.real univ * veilCost a γ)

theorem jetFrequency_nonneg (ρ : Measure ℝ) (γ a : ℝ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) :
    0 ≤ jetFrequency ρ γ a Λ L :=
  mul_nonneg (mul_nonneg hΛ hL) (mul_nonneg measureReal_nonneg (veilCost_nonneg _ _))

theorem principalRate_integral (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hγ : VerySoft γ)
    (hM : MaxwellBounds a Λ) (hc : Cubic h m L) (v : Velocity) :
    Integrable (Function.uncurry (jetMotion a h v)) ((spinLaw γ).prod ρ) ∧
    (∫ z, jetMotion a h v z.1 z.2 ∂(spinLaw γ).prod ρ) = principalRate ρ γ a h v := by
  let T (I : Word) (z : Spin × ℝ) := 2*partialD I h v *
    motion (thermal a 0) (partialD I h) h v z.2 z.1
  have ht (I) (hi : I ∈ wordsThrough 3) : Integrable (T I) ((spinLaw γ).prod ρ) :=
    (motion_prod_integrable hγ hM.base (hc.sup (mem_wordsThrough.mp hi))
      (hc.sup (I := []) (by simp)) v).const_mul _
  refine ⟨integrable_finset_sum _ ht,(integral_finset_sum _ ht).trans ?_⟩
  exact Finset.sum_congr rfl fun I _ => integral_const_mul _ _

theorem Cubic.principal_ineq (hc : Cubic h m L) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hγ : VerySoft γ) (hM : MaxwellBounds a Λ) (he : ∀ w, jetEnergy h w ≤ R) (v : Velocity) :
    principalRate ρ γ a h v + cubicDissipation ρ γ a m h v ≤
      jetFrequency ρ γ a Λ L * (R-jetEnergy h v) := by
  obtain ⟨hi,heq⟩ := principalRate_integral ρ hγ hM hc v
  have hd := hc.dissipation_integrable (ρ := ρ) hγ hM.base.temperature v
  have hs := (spinMajor_expected_prod hγ hM.base.temperature v ρ).scale
    (mul_nonneg (mul_nonneg hM.base.pos.le hc.pos.le) (sub_nonneg.mpr (he v)))
  have ht := integral_mono (hi.add hd) hs.integrable
    (fun z => hc.motion_ineq hM he v z.1 z.2)
  rw [integral_add' hi hd] at ht
  refine le_trans ?_ (ht.trans (hs.le.trans_eq (by unfold jetFrequency; ring)))
  rw [← heq]
  exact le_rfl

end FengWangKac.Boltzmann
