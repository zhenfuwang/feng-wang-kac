import FengWangKac.BoltzmannHSUzMass

/-! # Projected scores capture the full Fisher density on a nondegenerate set of partners -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}

def axis (x : Velocity) := incoming (x,0)

theorem axis_eq (x : Velocity) : ‖x‖ • (axis x : Velocity) = x := by
  simpa only [axis,speed,relative,sub_zero] using relative_eq (x,0)

theorem away_cap (hr : 0 ≤ r) (h₁ : e ∉ HSL.cap (d : Velocity) r)
    (h₂ : e ∉ HSL.cap ((-d : Direction) : Velocity) r) :
    r^2/2 ≤ 1 - (dot e d)^2 := by
  have h : r < ‖(e:Velocity) - (d:Velocity)‖ := not_le.mp h₁
  have h' : r < ‖(e:Velocity) - -(d:Velocity)‖ := not_le.mp h₂
  have hq : -1 ≤ dot e d ∧ dot e d ≤ 1 := abs_le.mp (abs_dot e d)
  have hl : r^2 ≤ 1 - 2*dot e d + 1 := by
    simpa [norm_sub_sq_real,dot] using pow_le_pow_left₀ hr h.le 2
  have hu : r^2 ≤ 1 + 2*dot e d + 1 := by
    simpa [sub_neg_eq_add,norm_add_sq_real,dot] using pow_le_pow_left₀ hr h'.le 2
  rcases le_total 0 (dot e d) with hx|hx
  · linarith only [hl,mul_le_mul_of_nonneg_left hq.2 hx]
  linarith only [hu,mul_le_mul_of_nonpos_left hq.1 hx]

theorem cross_upper (e : Direction) (x : Velocity) :
    ‖cross (e:Velocity) x‖^2 ≤ ‖x‖^2 := by
  rw [cross_norm_sq,unit_norm,one_pow,one_mul]
  exact sub_le_self _ (sq_nonneg _)

theorem transverse (hr : 0 ≤ r) (hw : w ∈ suitable v (axis x) r A) :
    r^2/2 * ‖x‖^2 ≤ ‖cross (incoming (v,w) : Velocity) x‖^2 := by
  have h₁ : incoming (v,w) ∉ HSL.cap (axis x : Velocity) r :=
    fun h => hw.2 (Or.inl (Or.inr ⟨hw.1,h⟩))
  have h₂ : incoming (v,w) ∉ HSL.cap ((-axis x : Direction) : Velocity) r :=
    fun h => hw.2 (Or.inr ⟨hw.1,h⟩)
  have he : ‖x‖ * dot (incoming (v,w)) (axis x) =
      ⟪(incoming (v,w) : Velocity),x⟫_ℝ := by rw [dot,← real_inner_smul_right,axis_eq]
  rw [cross_norm_sq,unit_norm,one_pow,one_mul,← he,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (away_cap hr h₁ h₂) (sq_nonneg ‖x‖)]

theorem suitable_speed (hw : w ∈ suitable v d r A) : speed (v,w) ∈ Icc r A := by
  refine ⟨?_,hw.1.le⟩
  by_contra! h
  apply hw.2
  exact Or.inl (Or.inl (mem_closedBall.mpr (by rw [dist_comm,dist_eq_norm]; exact h.le)))

def selector (v₀ : Velocity) (δ r A : ℝ) :=
  {p : Pair | p.1 ∈ closedBall v₀ δ ∧ speed p ∈ Icc r A}

theorem selector_meas (v₀ : Velocity) (δ r A : ℝ) : MeasurableSet (selector v₀ δ r A) :=
  (measurable_fst measurableSet_closedBall).inter (continuous_speed.measurable measurableSet_Icc)

def inside (f : Velocity → ℝ) (v₀ : Velocity) (δ r A : ℝ) :=
  (selector v₀ δ r A).indicator (fun p =>
    product f f p * ‖cross (incoming p : Velocity) (logGradient f p.1)‖^2)

def FisherAt (f : Velocity → ℝ) (v : Velocity) := f v * ‖logGradient f v‖^2

theorem fisherAt_eq (hf : LogSlice f c C a A L) (v : Velocity) :
    FisherAt f v = 4 * energyDensity (amplitude f) v := by
  rw [FisherAt,score_norm,amplitude_energy hf]
  ring

theorem fisherAt_pos (hf : PositiveDensity f) (v : Velocity) : 0 ≤ FisherAt f v :=
  mul_nonneg (hf.pos v).le (sq_nonneg _)

theorem fisherAt_int (hf : LogSlice f c C a A L) : Integrable (FisherAt f) := by
  rw [funext (fisherAt_eq hf)]
  exact (amplitude_energy_int hf).const_mul _

theorem fisherAt_integral (hf : LogSlice f c C a A L) : (∫ v, FisherAt f v) = information f := by
  simp_rw [fisherAt_eq hf,integral_const_mul,information]

theorem inside_pos (hf : PositiveDensity f) (v₀ : Velocity) (δ r A : ℝ) (p : Pair) :
    0 ≤ inside f v₀ δ r A p :=
  indicator_nonneg (fun _ _ => mul_nonneg (product_pos hf _).le (sq_nonneg _)) _

theorem inside_meas (hf : LogSlice f c C a A L) (v₀ : Velocity) (δ r E : ℝ) :
    Measurable (inside f v₀ δ r E) := by
  have hs : Measurable (logGradient f) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.measurable.comp (measurable_fderiv _ _)
  have hm := hf.continuous.measurable
  have hp : Measurable (product f f) := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hc : Continuous (fun p : Pair => cross p.1 p.2) :=
    Continuum.continuous_cross continuous_fst continuous_snd
  have hd : Measurable (fun p : Pair => (incoming p : Velocity)) :=
    measurable_subtype_coe.comp measurable_incoming
  exact (hp.mul ((hc.measurable.comp (hd.prodMk (hs.comp measurable_fst))).norm.pow_const
    (2:ℕ))).indicator (selector_meas _ _ _ _)

theorem inside_int (hf : LogSlice f c C a A L) (v₀ : Velocity) (δ r E : ℝ) :
    Integrable (inside f v₀ δ r E) := by
  have hp := hf.density
  refine ((fisherAt_int hf).mul_prod hp.integrable).mono'
    (inside_meas hf v₀ δ r E).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (inside_pos hp _ _ _ _ p)]
  by_cases h : p ∈ selector v₀ δ r E
  · rw [inside,indicator_of_mem h]
    refine (mul_le_mul_of_nonneg_left (cross_upper _ _) (product_pos hp p).le).trans_eq ?_
    unfold FisherAt product
    ring
  rw [inside,indicator_of_notMem h]
  exact mul_nonneg (fisherAt_pos hp _) (hp.pos _).le

end Fisher.LocalCap
end FengWangKac.Boltzmann
