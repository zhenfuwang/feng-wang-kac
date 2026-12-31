import FengWangKac.BoltzmannHSECone

/-! # Construction in the Gaussian cone by pointwise Picard iteration

The iterates are kept nonnegative by taking the positive part after time
integration. Their relative increments are summable uniformly throughout the
cone. The loss estimate will make the positive part inactive at the limit.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}


def next (f : Velocity → ℝ) (T : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  if t ∈ Icc 0 T then max (f v + ∫ r in Ioc 0 t, Q sphereRate (u r) (u r) v) 0 else 0

theorem next_eq (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (ht : t ∈ Icc 0 T)
    (v : Velocity) :
    next f T u t v = max (f v + ∫ r in (0:ℝ)..t, Q sphereRate (u r) (u r) v) 0 := by
  rw [next,if_pos ht,intervalIntegral.integral_of_le ht.1]

theorem next_measurable (hf : Measurable f) (hu : Measurable (Function.uncurry u)) (T : ℝ) :
    Measurable (Function.uncurry (next f T u)) := by
  let F (z : (ℝ × Velocity) × ℝ) :=
    if z.2 ∈ Ioc 0 z.1.1 then Q sphereRate (u z.2) (u z.2) z.1.2 else 0
  have hs : MeasurableSet {z : (ℝ × Velocity) × ℝ | z.2 ∈ Ioc 0 z.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hm : Measurable F := Measurable.ite hs
    ((measurable_Q sphereRate hu).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))) measurable_const
  have he (t : ℝ) (v : Velocity) :
      (∫ r in Ioc 0 t, Q sphereRate (u r) (u r) v) = ∫ r, F ((t,v),r) := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    dsimp only [F]
    by_cases h : r ∈ Ioc 0 t
    · rw [indicator_of_mem h,if_pos h]
    rw [indicator_of_notMem h,if_neg h]
  change Measurable (fun z : ℝ × Velocity => next f T u z.1 z.2)
  simp_rw [next,he]
  exact Measurable.ite (measurable_fst measurableSet_Icc)
    (((hf.comp measurable_snd).add (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable).max measurable_const) measurable_const

theorem Cone.step (hu : Cone u T C a) (hf : Band f C a) : Cone (next f T u) T C a := by
  refine ⟨hu.amplitude,hu.decay,hu.small,next_measurable hf.measurable hu.measurable _,
    fun t ht v => ?_,fun t ht v => ?_⟩
  · rw [next_eq _ _ ht]
    exact le_max_right _ _
  rw [next_eq _ _ ht]
  exact max_le (by linarith only [hu.integral ht v,hf.upper v]) (roof_nonneg hu.amplitude _ _ _)

theorem Cone.step_contraction (hu : Cone u T C a) (hu' : Cone u' T C a)
    (hd : 0 ≤ δ) (hh : ∀ r ∈ Icc 0 T, ∀ v, |u r v - u' r v| ≤ δ * roof C a r v)
    (f : Velocity → ℝ) (ht : t ∈ Icc 0 T) (v : Velocity) :
    |next f T u t v - next f T u' t v| ≤ δ/2 * roof C a t v := by
  rw [next_eq _ _ ht,next_eq _ _ ht]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [add_sub_add_left_eq_sub]
  exact hu.contraction hu' hd hh ht v

def picard (f : Velocity → ℝ) (T : ℝ) : ℕ → ℝ → Velocity → ℝ
  | 0 => fun _ _ => 0
  | n+1 => next f T (picard f T n)

theorem picard_cone (hf : Band f C a) (hC : 0 ≤ C) (hT : T ≤ lifetime C a) (n : ℕ) :
    Cone (picard f T n) T C a := by
  induction n with
  | zero =>
    exact ⟨hC,hf.decay,hT,measurable_const,fun _ _ _ => le_rfl,fun _ _ v => roof_nonneg hC _ _ v⟩
  | succ n ih => exact ih.step hf

theorem picard_increments (hf : Band f C a) (hC : 0 ≤ C) (hT : T ≤ lifetime C a)
    (n : ℕ) (ht : t ∈ Icc 0 T) (v : Velocity) :
    |picard f T n t v - picard f T (n+1) t v| ≤ (1/2:ℝ)^n * roof C a t v := by
  have hc := picard_cone hf hC hT
  induction n generalizing t v with
  | zero =>
    rw [picard,zero_sub,abs_neg,abs_of_nonneg ((hc 1).nonneg _ ht _),pow_zero,one_mul]
    exact (hc 1).upper _ ht _
  | succ n ih =>
    rw [pow_succ,← div_eq_mul_one_div]
    exact (hc n).step_contraction (hc (n+1)) (by positivity)
      (fun _ hr w => ih hr w) f ht v

theorem picard_geometric (hf : Band f C a) (hC : 0 ≤ C) (hT : T ≤ lifetime C a)
    (t : ℝ) (v : Velocity) (n : ℕ) :
    dist (picard f T n t v) (picard f T (n+1) t v) ≤ roof C a t v * (1/2:ℝ)^n := by
  rw [Real.dist_eq,mul_comm]
  by_cases ht : t ∈ Icc 0 T
  · exact picard_increments hf hC hT n ht v
  have he (j : ℕ) : picard f T j t v = 0 := by
    cases j with
    | zero => rfl
    | succ j => rw [picard,next,if_neg ht]
  rw [he,he,sub_zero,abs_zero]
  exact mul_nonneg (by positivity) (roof_nonneg hC _ _ _)

theorem fixed_point (hf : Band f C a) (hC : 0 ≤ C) (hT : T ≤ lifetime C a) :
    ∃ u, Cone u T C a ∧ ∀ t ∈ Icc 0 T, ∀ v, u t v = next f T u t v := by
  have hc := picard_cone hf hC hT
  let u (t : ℝ) (v : Velocity) := limUnder atTop fun n => picard f T n t v
  have he (t : ℝ) (v : Velocity) : Tendsto (fun n => picard f T n t v) atTop (𝓝 (u t v)) :=
    (cauchySeq_of_le_geometric _ _ one_half_lt_one
      (picard_geometric hf hC hT t v)).tendsto_limUnder
  have hu : Cone u T C a := by
    refine ⟨hC,hf.decay,hT,?_,fun t ht v => ?_,fun t ht v => ?_⟩
    · exact measurable_of_tendsto_metrizable' atTop (fun n => (hc n).measurable)
        (tendsto_pi_nhds.mpr fun z => he z.1 z.2)
    · exact ge_of_tendsto' (he t v) fun n => (hc n).nonneg _ ht _
    exact le_of_tendsto' (he t v) fun n => (hc n).upper _ ht _
  refine ⟨u,hu,fun t ht v => ?_⟩
  let d (n : ℕ) := (1/2:ℝ)^n / (1-1/2)
  have hd (n : ℕ) (r : ℝ) (_hr : r ∈ Icc 0 T) (w : Velocity) :
      |picard f T n r w - u r w| ≤ d n * roof C a r w := by
    rw [← Real.dist_eq]
    refine (dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one
      (picard_geometric hf hC hT r w) (he r w) n).trans_eq ?_
    unfold d
    ring
  have hh (n : ℕ) : |picard f T (n+1) t v - next f T u t v| ≤ d n / 2 * roof C a t v :=
    (hc n).step_contraction hu (by unfold d; positivity) (hd n) f ht v
  have hs := ((he t v).comp (tendsto_add_atTop_nat 1)).sub
    (tendsto_const_nhds (x := next f T u t v))
  have hlim : Tendsto (fun n => d n / 2 * roof C a t v) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) one_half_lt_one
    simpa [d] using (((hp.div_const (1 - 1/2)).div_const 2).mul_const (roof C a t v))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' hs.abs hlim hh))

end FengWangKac.Boltzmann.HSE
