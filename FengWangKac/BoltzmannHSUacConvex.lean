import FengWangKac.BoltzmannHSUabAngular
import FengWangKac.BoltzmannHSLlMix
import FengWangKac.BoltzmannHSUdClassical

/-! # Fisher convexity and uniform costs under regularization by a second density -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}

theorem score_norm (hf : LogSlice f c C a A L) (v : Velocity) :
    ‖fderiv ℝ f v‖ = f v * ‖fderiv ℝ (logDensity f) v‖ := by
  have hh := (hf.logControl.diff v).hasFDerivAt.exp
  have he : (fun v => exp (logDensity f v)) = f :=
    funext fun v => Real.exp_log (hf.density.pos v)
  rw [he,congrFun he v] at hh
  rw [hh.fderiv,norm_smul,Real.norm_of_nonneg (hf.density.pos v).le]

theorem convex_score (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : 0 < y+z)
    (h₀ : 0 ≤ y₀) (h : (y+z)*y₀ ≤ y*a₁ + z*a₂) :
    (y+z)*y₀^2 ≤ y*a₁^2 + z*a₂^2 := by
  have hh := pow_le_pow_left₀ (mul_nonneg hs.le h₀) h 2
  apply le_of_mul_le_mul_left _ hs
  linarith only [hh,mul_nonneg (mul_nonneg hy hz) (sq_nonneg (a₁-a₂))]

theorem mix_energy (hf : LogSlice f c C a A L) (hg : LogSlice g c₀ C₀ a₀ A₀ L₀)
    (he : δ ∈ Icc (0:ℝ) 1) (hh : LogSlice (mix δ f g) y z y₀ z₀ K) (v : Velocity) :
    energyDensity (amplitude (mix δ f g)) v ≤
      (1-δ) * energyDensity (amplitude f) v + δ * energyDensity (amplitude g) v := by
  have hs := sub_nonneg.mpr he.2
  have hd := ((LongTime.slice_c1 hf).differentiable le_rfl v).hasFDerivAt
  have hd' := ((LongTime.slice_c1 hg).differentiable le_rfl v).hasFDerivAt
  have h₁ : ‖fderiv ℝ (mix δ f g) v‖ ≤
      (1-δ) * ‖fderiv ℝ f v‖ + δ * ‖fderiv ℝ g v‖ := by
    change ‖fderiv ℝ ((fun v => (1-δ) * f v) + (fun v => δ * g v)) v‖ ≤ _
    rw [((hd.const_mul (1-δ)).add (hd'.const_mul δ)).fderiv]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg he.1]
  rw [score_norm hf,score_norm hg,score_norm hh,← mul_assoc (1-δ),← mul_assoc δ] at h₁
  have h₂ := convex_score (mul_nonneg hs (hf.density.pos v).le)
    (mul_nonneg he.1 (hg.density.pos v).le) (hh.density.pos v) (norm_nonneg _) h₁
  rw [amplitude_energy hh,amplitude_energy hf,amplitude_energy hg]
  unfold mix at *
  linarith only [h₂]

theorem mix_information (hf : LogSlice f c C a A L) (hg : LogSlice g c₀ C₀ a₀ A₀ L₀)
    (he : δ ∈ Icc (0:ℝ) 1) (hh : LogSlice (mix δ f g) y z y₀ z₀ K) :
    information (mix δ f g) ≤ (1-δ) * information f + δ * information g := by
  have h₁ := (amplitude_energy_int hf).const_mul (1-δ)
  have h₂ := (amplitude_energy_int hg).const_mul δ
  have hi := integral_mono (amplitude_energy_int hh) (h₁.add h₂) (mix_energy hf hg he hh)
  simp only [Pi.add_apply] at hi
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul] at hi
  unfold information
  linarith only [hi]

theorem mix_moment (hf : LogSlice f c C a A L) (hg : LogSlice g c₀ C₀ a₀ A₀ L₀)
    (hm : 0 < m) (δ : ℝ) :
    Relaxation.moment m (mix δ f g) =
      (1-δ)*Relaxation.moment m f + δ*Relaxation.moment m g := by
  have h₁ := (Relaxation.weight_int hf hm).const_mul (1-δ)
  have h₂ := (Relaxation.weight_int hg hm).const_mul δ
  unfold Relaxation.moment
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards with v
  simp only [Relaxation.weight,mix]
  ring

theorem mix_cubic (hf : LogSlice f c C a A L) (hg : LogSlice g c₀ C₀ a₀ A₀ L₀)
    (he : δ ∈ Icc (0:ℝ) 1) (hB : Expected volume (fun v => f v^3) B)
    (hM : Expected volume (fun v => g v^3) M) :
    Expected volume (fun v => mix δ f g v ^ 3) ((1-δ)*B + δ*M) := by
  have hm := hf.continuous.measurable
  have hn := hg.continuous.measurable
  have hs := sub_nonneg.mpr he.2
  have hh := mix_density hf.density hg.density he
  refine ((hB.scale hs).add (hM.scale he.1)).mono
    (((measurable_const.mul hm).add (measurable_const.mul hn)).pow_const _)
    (fun v => pow_nonneg (hh.pos v).le _) (fun v => ?_)
  exact (convexOn_pow 3).2 (mem_Ici.mpr (hf.density.pos v).le)
    (mem_Ici.mpr (hg.density.pos v).le) hs he.1 (sub_add_cancel _ _)

theorem crude_cubic (hf : LogSlice f c C a A L) :
    Expected volume (fun v => f v^3) (C^2) := by
  have hh : Expected volume f 1 := ⟨hf.density.integrable,hf.density.mass.le⟩
  refine ((hh.scale (sq_nonneg C)).trans (mul_one _).le).mono
    (hf.continuous.measurable.pow_const 3) (fun v => pow_nonneg (hf.density.pos v).le _) ?_
  intro v
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hf.density.pos _).le (hf.bounds.upper_const _) _) (hf.density.pos _).le

theorem mix_bound (he : δ ∈ Icc (0:ℝ) 1) (hx : y ≤ K) (hz : δ*z ≤ 1) :
    (1-δ)*y + δ*z ≤ |K|+1 :=
  add_le_add ((mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _)) (sub_nonneg.mpr he.2)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ he.1))) hz

theorem mix_dom (hf : PositiveDensity f) (hg : PositiveDensity g) (he : δ ∈ Ioc (0:ℝ) (1/2))
    (v : Velocity) : f v ≤ 2 * mix δ f g v := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_right he.2 (hf.pos v).le,mul_nonneg he.1.le (hg.pos v).le]

theorem mix_envelope (hf : Datum f C a L) (hg : Datum g C₀ a₀ L₀)
    (he : δ ∈ Ioc (0:ℝ) (1/2)) (hc : 0 < c) (hA : 0 < A)
    (h : ∀ v, bell c A v ≤ f v) (hB : Expected volume (fun v => f v^3) B)
    (hi : information f ≤ I) (hM : Relaxation.moment (2*degree m) f ≤ M)
    (hb : δ * C₀^2 ≤ 1) (hi' : δ * information g ≤ 1)
    (hm : δ * Relaxation.moment (2*degree m) g ≤ 1) :
    Envelope (mix δ f g) (floorCost (c/2) A) (|B|+1) (|I|+1) (|M|+1) m := by
  have hδ : δ ∈ Icc (0:ℝ) 1 := ⟨he.1.le,by linarith [he.2]⟩
  have hh := (hf.mix hg hδ).slice
  refine ⟨floor_estimate hh.density (half_pos hc) hA ?_,
    (mix_cubic hf.slice hg.slice hδ hB (crude_cubic hg.slice)).trans (mix_bound hδ le_rfl hb),
    (mix_information hf.slice hg.slice hδ hh).trans (mix_bound hδ hi hi'),?_⟩
  · intro v
    have hl := (h v).trans (mix_dom hf.density hg.density he v)
    unfold bell at *
    linarith only [hl]
  rw [mix_moment hf.slice hg.slice (by unfold degree; positivity)]
  exact mix_bound hδ hM hm

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
