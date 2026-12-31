import FengWangKac.BoltzmannHSUPositive
import FengWangKac.BoltzmannHSUVelocity

/-! # Positive differences and weighted transport costs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

def gap (f g : Velocity → ℝ) (v : Velocity) := excess (f v - g v)
def side (f g : Velocity → ℝ) (v : Velocity) := active (f v - g v)

def weight (v : Velocity) := 1 + ‖v‖^2
def heavy (f : Velocity → ℝ) (v : Velocity) := weight v * f v
def massCost (f : Velocity → ℝ) := ∫ v, heavy f v
def gapCost (f g : Velocity → ℝ) := massCost (gap f g)

theorem Finite.gap_le (hf : Finite f) (hg : Finite g) (v : Velocity) :
    gap f g v ≤ f v := max_le (sub_le_self _ (hg.pos v)) (hf.pos v)

theorem gap_pos (f g : Velocity → ℝ) (v : Velocity) : 0 ≤ gap f g v := excess_pos _

theorem gap_sub (f g : Velocity → ℝ) (v : Velocity) :
    gap f g v - gap g f v = f v - g v := by unfold gap excess; grind

theorem gap_meas (hf : Measurable f) (hg : Measurable g) : Measurable (gap f g) :=
  (hf.sub hg).max measurable_const

theorem Finite.mono (hf : Finite f) (hm : Measurable g)
    (hp : ∀ v, 0 ≤ g v) (hle : ∀ v, g v ≤ f v) : Finite g := by
  refine ⟨hm,hp,hf.density.mono' hm.aestronglyMeasurable ?_,
    hf.first_int.mono' (hm.mul measurable_id.norm).aestronglyMeasurable ?_⟩
  · filter_upwards with v
    rw [Real.norm_of_nonneg (hp v)]
    exact hle v
  filter_upwards with v
  rw [first,Real.norm_of_nonneg (mul_nonneg (hp _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hle v) (norm_nonneg _)

theorem Finite.gap (hf : Finite f) (hg : Finite g) : Finite (HSU.gap f g) :=
  hf.mono (gap_meas hf.meas hg.meas) (gap_pos _ _) (hf.gap_le hg)

theorem weight_pos (v : Velocity) : 0 < weight v := by unfold weight; positivity
theorem weight_meas : Measurable weight := by unfold weight; fun_prop

theorem heavy_pos (hf : Finite f) (v : Velocity) : 0 ≤ heavy f v :=
  mul_nonneg (weight_pos v).le (hf.pos v)

theorem heavy_meas (hf : Measurable f) : Measurable (heavy f) := weight_meas.mul hf

theorem heavy_int (hk : KineticBound f E) : Integrable (heavy f) := by
  refine (hk.density_int.add'' hk.integrable).congr (ae_of_all _ fun v => ?_)
  simp only [heavy,weight]
  ring

theorem massCost_eq (hk : KineticBound f E) : massCost f = 1 + HSE.kineticEnergy f := by
  have he : heavy f = fun v => f v + f v * ‖v‖^2 := by funext v; unfold heavy weight; ring
  rw [massCost,he,integral_add hk.density_int hk.integrable,hk.mass]
  rfl

theorem heavy_gap_le (hf : Finite f) (hg : Finite g) (v : Velocity) :
    heavy (gap f g) v ≤ heavy f v :=
  mul_le_mul_of_nonneg_left (hf.gap_le hg _) (weight_pos _).le

theorem heavy_gap_int (hf : Finite f) (hg : Finite g) (hk : KineticBound f E) :
    Integrable (heavy (gap f g)) := by
  refine (heavy_int hk).mono' (heavy_meas (hf.gap hg).meas).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (heavy_pos (hf.gap hg) _)]
  exact heavy_gap_le hf hg _

theorem gapCost_le (hf : Finite f) (hg : Finite g) (hk : KineticBound f E) :
    gapCost f g ≤ massCost f :=
  integral_mono (heavy_gap_int hf hg hk) (heavy_int hk) (heavy_gap_le hf hg)

theorem gapCost_pos (f g : Velocity → ℝ) : 0 ≤ gapCost f g :=
  integral_nonneg fun v => mul_nonneg (weight_pos v).le (gap_pos f g v)

theorem gapCost_flip (hf : Finite f) (hg : Finite g) (hk : KineticBound f E)
    (hl : KineticBound g E) (he : E ≤ HSE.kineticEnergy f) : gapCost g f ≤ gapCost f g := by
  have hh : massCost g ≤ massCost f := by
    rw [massCost_eq hk,massCost_eq hl]
    exact add_le_add le_rfl (hl.energy.trans he)
  have h : gapCost f g - gapCost g f = massCost f - massCost g := by
    unfold gapCost massCost
    rw [← integral_sub (heavy_gap_int hf hg hk) (heavy_gap_int hg hf hl),
      ← integral_sub (heavy_int hk) (heavy_int hl)]
    exact integral_congr_ae (ae_of_all _ fun v => by
      simp only [heavy,← mul_sub,gap_sub])
  linarith only [h,hh]

def linearCost (f : Velocity → ℝ) := ∫ v, line f v
theorem linearCost_pos (hf : Finite f) : 0 ≤ linearCost f := integral_nonneg hf.line_pos

theorem price_linear (hf : Finite f) (hg : Finite g) (p : Pair) :
    price f g p ≤ line f p.1 * heavy g p.2 := by
  have hs : speed p ≤ (1+‖p.1‖) * weight p.2 := by
    apply (norm_sub_le p.1 p.2).trans
    unfold weight
    linarith only [sq_nonneg (‖p.2‖-1),sq_nonneg ‖p.2‖,
      mul_nonneg (norm_nonneg p.1) (sq_nonneg ‖p.2‖)]
  refine (mul_le_mul_of_nonneg_right hs (mul_nonneg (hf.pos _) (hg.pos _))).trans_eq ?_
  unfold heavy line
  ring

theorem integral_transport (hf : Finite f) (hg : Finite g) (hi : Integrable (heavy g)) :
    (∫ p, price f g p) ≤ linearCost f * massCost g := by
  apply (integral_mono (hf.price_int hg) (hf.line_int.mul_prod hi) (price_linear hf hg)).trans_eq
  exact integral_prod_mul (line f) (heavy g)

theorem heavy_finite (hf : TwoGaussians f c C a A) (hm : Measurable f) :
    Finite (heavy f) := by
  have he : heavy f = loaded 1 1 f := by
    funext v
    simp [loaded,load,poly,heavy,weight]
  rw [he]
  exact finite_loaded 1 zero_le_one hf hm

theorem heavy_twice (hf : TwoGaussians f c C a A) (hm : Measurable f) :
    Finite (heavy (heavy f)) := by
  have he : heavy (heavy f) = loaded 2 2 f := by
    funext v
    simp only [loaded,load,poly,heavy,weight,Nat.cast_ofNat]
    ring
  rw [he]
  exact finite_loaded 2 (by norm_num) hf hm

def budget (C a : ℝ) := linearCost (heavy (heavy (bell C a)))

theorem bell_both (hC : 0 < C) (ha : 0 < a) : TwoGaussians (bell C a) C C a a :=
  ⟨hC,hC,ha,ha,fun _ => le_rfl,fun _ => le_rfl⟩

theorem budget_pos (hC : 0 < C) (ha : 0 < a) : 0 ≤ budget C a :=
  linearCost_pos (heavy_twice (bell_both hC ha) (by unfold bell; fun_prop))

theorem budget_bound (hf : TwoGaussians f c C a A) (hm : Measurable f) :
    linearCost (heavy f) ≤ budget C a ∧ linearCost (heavy (heavy f)) ≤ budget C a := by
  have hb := heavy_twice (bell_both hf.upper_pos hf.decay) (by unfold bell; fun_prop)
  have hi := heavy_twice hf hm
  have h : linearCost (heavy (heavy f)) ≤ budget C a := by
    apply integral_mono hi.line_int hb.line_int
    intro v
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hf.upper _) (weight_pos v).le)
        (weight_pos v).le) (by positivity)
  refine ⟨le_trans ?_ h,h⟩
  apply integral_mono (heavy_finite hf hm).line_int hi.line_int
  intro v
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ((heavy_finite hf hm).pos _)
    (le_add_of_nonneg_right (sq_nonneg _))) (by positivity)

end FengWangKac.Boltzmann.HSU
