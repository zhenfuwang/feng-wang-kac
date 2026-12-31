import FengWangKac.BoltzmannHSUtQuartic

/-! # Continuity of the radial pair measure under a uniform cubic bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {ψ : Velocity → ℝ} {P₀ : Pair → ℝ}

def mass (γ : ℝ) := ∫ z, localPower γ z

theorem mass_nn (γ : ℝ) : 0 ≤ mass γ := integral_nonneg (localPower_nonneg γ)

theorem radial_expected :
    Expected (radialPairs γ) P₀ K ↔
    Expected (volume.prod volume) (fun p : Pair => speed p ^ γ * P₀ p) K := by
  have hn : ∀ᵐ p : Pair ∂volume, ENNReal.ofReal (speed p ^ γ) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he := integrable_withDensity_iff_integrable_smul' (g := P₀) (radialPairs_meas γ) hn
  have hi := integral_withDensity_eq_integral_toReal_smul (radialPairs_meas γ) hn P₀
  have hs (p : Pair) : 0 ≤ speed p ^ γ := rpow_nonneg (norm_nonneg _) _
  simp only [ENNReal.toReal_ofReal (hs _),smul_eq_mul] at he hi
  exact ⟨fun h => ⟨he.mp h.integrable,hi.symm.trans_le h.le⟩,
    fun h => ⟨he.mpr h.integrable,hi.trans_le h.le⟩⟩

theorem near_coordinate (hγ : VerySoft γ) (hm : Measurable ψ)
    (hp : ∀ v, 0 ≤ ψ v) (h : Expected volume ψ K) :
    Expected (volume.prod volume)
      (fun p : Pair => localPower γ (p.1-p.2) * ψ p.1) (mass γ * K) := by
  have hh : Measurable (localPower γ) := by
    unfold localPower
    exact ((measurable_id.pow_const _).indicator measurableSet_Iio).comp measurable_id.norm
  refine Temporal.joint ((hh.comp (measurable_fst.sub measurable_snd)).mul
    (hm.comp measurable_fst)) (fun _ => mul_nonneg (localPower_nonneg _ _) (hp _))
    (h.scale (mass_nn γ)) (ae_of_all _ fun v => ?_)
  exact ⟨((integrable_comp_sub_left _ v).mpr hγ.localPower_integrable).mul_const (ψ v),
    le_of_eq (by dsimp; rw [integral_mul_const,integral_sub_left_eq_self]; rfl)⟩

theorem mixed_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hδ : 0 < δ) :
    x * |y-z| ≤ δ * x^3 + δ * (y^3 + z^3) + δ⁻¹ * |y-z| := by
  by_cases h : x ≤ δ⁻¹
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  have hh : 1 ≤ δ*x := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hδ).mp (le_of_not_ge h)
  have hd : x^2 * |y-z| ≤ x^3 + (y^3 + z^3) := by
    by_cases h' : |y-z| ≤ x
    · exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq
        (by ring)) (by positivity)
    have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (le_of_not_ge h') 2)
      (abs_nonneg (y-z))
    refine le_add_of_nonneg_of_le (by positivity) (hp.trans ?_)
    rw [← pow_succ]
    rcases le_total y z with h''|h''
    · rw [abs_of_nonpos (sub_nonpos.mpr h'')]
      exact le_add_of_nonneg_of_le (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) _)
    rw [abs_of_nonneg (sub_nonneg.mpr h'')]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hd hδ.le,
    mul_le_mul_of_nonneg_right hh (mul_nonneg hx (abs_nonneg (y-z)))]

def bound (γ B δ d : ℝ) := δ*(mass γ * B) + δ*(mass γ * (B+B)) + δ⁻¹*(mass γ*d) + d

theorem mixed_expected (hγ : VerySoft γ) (hf : Density f) (hg : Density g)
    (hB : Expected volume (fun v => f v^3) B)
    (hB' : Expected volume (fun v => g v^3) B) (hδ : 0 < δ) :
    Expected (volume.prod volume)
      (fun p : Pair => speed p ^ γ * (f p.1 * |f p.2 - g p.2|))
      (bound γ B δ (velocityL1 f g)) := by
  have hp : Expected volume (fun v => |f v - g v|) (velocityL1 f g) :=
    ⟨(hf.integrable.sub hg.integrable).abs,le_rfl⟩
  have h₁ := (near_coordinate hγ (hf.measurable.pow_const 3)
    (fun v => pow_nonneg (hf.nonneg v) 3) hB).scale hδ.le
  have h₂ := (Temporal.reverse (near_coordinate hγ ((hf.measurable.pow_const 3).add
    (hg.measurable.pow_const 3)) (fun v => add_nonneg (pow_nonneg (hf.nonneg v) 3)
      (pow_nonneg (hg.nonneg v) 3)) (hB.add hB'))).scale hδ.le
  have h₃ := (Temporal.reverse (near_coordinate hγ (hf.measurable.sub hg.measurable).abs
    (fun _ => abs_nonneg _) hp)).scale (inv_nonneg.mpr hδ.le)
  have h₄ : Expected (volume.prod volume)
      (fun p : Pair => f p.1 * |f p.2 - g p.2|) (velocityL1 f g) := by
    refine ⟨hf.integrable.mul_prod hp.integrable,?_⟩
    rw [integral_prod_mul f (fun v => |f v - g v|),hf.mass,one_mul]
    exact le_rfl
  refine (((h₁.add h₂).add h₃).add h₄).mono ((continuous_speed.measurable.pow_const _).mul
    ((hf.measurable.comp measurable_fst).mul (((hf.measurable.sub hg.measurable).abs).comp
      measurable_snd))) (fun p => mul_nonneg (rpow_nonneg (norm_nonneg _) _)
        (mul_nonneg (hf.nonneg _) (abs_nonneg _))) ?_
  rintro ⟨v,w⟩
  simp only [speed,relative,Prod.swap_prod_mk,localPower,norm_sub_rev w v]
  have hv := hf.nonneg v
  have hw := hf.nonneg w
  have gw := hg.nonneg w
  by_cases h : ‖v-w‖ < 1
  · rw [indicator_of_mem (show ‖v-w‖ ∈ Iio 1 from h)]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (mixed_bound hv hw gw hδ)
      (show 0 ≤ ‖v-w‖^γ by positivity)]
  rw [indicator_of_notMem (show ‖v-w‖ ∉ Iio 1 from h)]
  have hk : ‖v-w‖^γ ≤ 1 := (rpow_le_rpow_of_exponent_le (le_of_not_gt h)
    (show γ ≤ 0 by linarith [hγ.2])).trans_eq (rpow_zero _)
  simpa only [zero_mul,mul_zero,zero_add] using
    mul_le_of_le_one_left (show 0 ≤ f v * |f w - g w| by positivity) hk

def pairGap (f g : Velocity → ℝ) (p : Pair) :=
  |product f f p - product g g p|

theorem pair_expected (hγ : VerySoft γ) (hf : Density f) (hg : Density g)
    (hB : Expected volume (fun v => f v^3) B)
    (hB' : Expected volume (fun v => g v^3) B) (hδ : 0 < δ) :
    Expected (radialPairs γ) (pairGap f g)
      (2 * bound γ B δ (velocityL1 f g)) := by
  have h₁ := mixed_expected hγ hf hg hB hB' hδ
  have h₂ := Temporal.reverse (mixed_expected hγ hg hf hB' hB hδ)
  rw [show velocityL1 g f = velocityL1 f g by
    apply integral_congr_ae; exact ae_of_all _ fun _ => abs_sub_comm _ _] at h₂
  rw [radial_expected,two_mul]
  have hm := hf.measurable
  have hm' := hg.measurable
  refine (h₁.add h₂).mono ((continuous_speed.measurable.pow_const γ).mul
    (by unfold pairGap product; fun_prop)) (fun p =>
      mul_nonneg (rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)) ?_
  rintro ⟨v,w⟩
  simp only [speed,relative,Prod.swap_prod_mk,pairGap,product,norm_sub_rev w v,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show f v * f w - g v * g w =
    f v * (f w - g w) - g w * (g v - f v) by ring]
  exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg (hf.nonneg v),
    abs_of_nonneg (hg.nonneg w)])

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
