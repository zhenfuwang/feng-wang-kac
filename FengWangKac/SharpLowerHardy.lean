import FengWangKac.SharpLowerRadialCost

/-! # A uniform inverse-square bound for every distinct pair of particle labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower
open FisherHardy First
variable {n : ℕ} {F : Configuration n → ℝ} {i j : Fin n} {ε B I : ℝ}

def inverse (v w : Velocity) := ‖v-w‖⁻¹

theorem inverse_nonneg (v w : Velocity) : 0 ≤ inverse v w := inv_nonneg.mpr (norm_nonneg _)

theorem inverse_meas : Measurable (Function.uncurry inverse) := by
  unfold Function.uncurry inverse
  fun_prop

theorem weight_limit (i : Fin n) (V : Configuration n) :
    Tendsto (fun m => weight m i V) atTop (𝓝 1) := by
  refine (cut_limit (Cross.other i V)).congr' ?_
  filter_upwards [cutoff_eventually (V i)] with m hm
  rw [weight,hm.1,mul_one]

def regularization (m : ℕ) := 1 / ((m:ℝ)+1)

theorem regularization_pos (m : ℕ) : 0 < regularization m := by
  unfold regularization
  positivity

theorem hardyTest_limit (i j : Fin n) (V : Configuration n) :
    Tendsto (fun m => ‖hardyTest m (regularization m) i j V‖^2) atTop
      (𝓝 (inverse (V i) (V j) ^ 2)) := by
  by_cases hv : V i = V j
  · simp [hardyTest,radial,field,hv,inverse]
  let x := V i - V j
  have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
  have hl : Tendsto (fun m => ‖x‖^2 + regularization m) atTop (𝓝 (‖x‖^2)) := by
    simpa only [add_zero,regularization] using
      (tendsto_const_nhds (x := ‖x‖^2)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hw := weight_limit i V
  have ht := (hw.smul (hw.smul ((hl.inv₀ (pow_ne_zero 2 hx)).smul
    (tendsto_const_nhds (x := x))))).norm.pow 2
  rw [one_smul,one_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖^2)⁻¹),
    show (‖x‖^2)⁻¹ * ‖x‖ = ‖x‖⁻¹ by field_simp] at ht
  exact ht

def PairHardy (F : Configuration n → ℝ) (C : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    Integrable (fun V => F V * inverse (V i) (V j) ^ 2) ∧
    (∫ V, F V * inverse (V i) (V j) ^ 2) ≤ C

theorem pair_hardy (hi : Integrable F) (hn : ∀ᵐ V, 0 ≤ F V) (hm : (∫ V, F V) = 1)
    (h : ParticleFisherBound F I) (hb : ∀ m v, ‖gradient (cutoff m) v‖ ≤ B) :
    PairHardy F (hardyCost I B) := by
  intro i j hij
  let X := fun m V => ‖hardyTest m (regularization m) i j V‖^2 * F V
  have hx (m : ℕ) : Integrable (X m) ∧ (∫ V, X m V) ≤ hardyCost I B :=
    hardyTest_cost hi hn hm h hb m (regularization_pos m) hij
  have hp (m : ℕ) : 0 ≤ᵐ[volume] X m :=
    hn.mono fun _ hv => mul_nonneg (sq_nonneg _) hv
  have ht : ∀ᵐ V ∂volume, Tendsto (fun m => X m V) atTop
      (𝓝 (F V * inverse (V i) (V j) ^ 2)) := by
    filter_upwards with V
    rw [mul_comm]
    exact (hardyTest_limit i j V).mul_const (F V)
  have hl : liminf (fun m => ENNReal.ofReal (∫ V, X m V)) atTop ≤ ENNReal.ofReal (hardyCost I B) :=
    liminf_le_of_frequently_le (Eventually.frequently
      (Eventually.of_forall fun m => ENNReal.ofReal_le_ofReal (hx m).2))
  obtain ⟨hj,hj'⟩ := KacDiagonal.fatou_limit (fun m => (hx m).1) hp ht
    (hl.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hj,(ENNReal.ofReal_le_ofReal_iff (by unfold hardyCost; positivity)).mp (hj'.trans hl)⟩

end FengWangKac.Sharp.Lower
