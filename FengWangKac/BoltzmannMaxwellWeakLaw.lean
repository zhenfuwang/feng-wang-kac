import FengWangKac.BoltzmannWeakGain
import FengWangKac.BoltzmannWeakTail
import FengWangKac.BoltzmannMeasureDuhamel

/-! # Time-integrated Maxwell equation in the bounded-energy class -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

/-- Weak solutions on the half-line. The upper bound on the temperature
suffices for the comparison argument. Conservation is checked separately. -/
structure MaxwellWeak (b : Angular) (m : ℝ → Measure Velocity) (M : ℝ) : Prop where
  prob : ∀ t, 0 ≤ t → IsProbabilityMeasure (m t)
  energy : ∀ t, 0 ≤ t → HasEnergy (m t)
  bound : ∀ t, 0 ≤ t → temperature (m t) ≤ M
  equation : ∀ {ψ : Velocity → ℝ} {C : ℝ}, TestBound ψ C → ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => weakRate b (m s) ψ) volume 0 t ∧
      (∫ s in (0:ℝ)..t, weakRate b (m s) ψ) = meanTest (m t) ψ - meanTest (m 0) ψ

theorem TestBound.as_unit (h : TestBound ψ C) :
    ∃ P : UnitTest, ∀ μ : Measure Velocity, meanTest μ ψ = (C+1)*meanTest μ P.val := by
  have hp := add_pos_of_nonneg_of_pos h.nonneg zero_lt_one
  refine ⟨⟨fun v => (C+1)⁻¹*ψ v,measurable_const.mul h.smooth.continuous.measurable,?_⟩,?_⟩
  · intro v
    rw [norm_mul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
    exact (h.value v).trans (le_add_of_nonneg_right zero_le_one)
  intro μ
  simp only [meanTest,integral_const_mul,mul_inv_cancel_left₀ hp.ne']

theorem MeasureEquation.weak_continuous (h : MeasureEquation b m) (hb : b.Cutoff)
    (hψ : TestBound ψ C) :
    ContinuousOn (fun s => weakRate b (m s) ψ) (Ici 0) := by
  obtain ⟨P,hP⟩ := hψ.as_unit
  refine ((continuousOn_const (c := b.mass)).mul (((continuousOn_const (c := C+1)).mul (h.gain_continuous hb P)).sub
    ((continuousOn_const (c := C+1)).mul (h.continuous P)))).congr ?_
  intro t ht
  haveI := h.prob t ht
  exact (weakRate_cutoff hb hψ.smooth.continuous hψ.value).trans (by rw [hP,hP])

theorem MeasureEquation.weak_derivative (h : MeasureEquation b m) (hb : b.Cutoff)
    (hψ : TestBound ψ C) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => meanTest (m s) ψ) (weakRate b (m t) ψ) (Ici 0) t := by
  haveI := h.prob t ht
  obtain ⟨P,hP⟩ := hψ.as_unit
  rw [weakRate_cutoff hb hψ.smooth.continuous hψ.value]
  simp_rw [hP]
  rw [← mul_sub,mul_left_comm]
  exact (h.derivative P t ht).const_mul (C+1)

theorem MeasureEquation.to_weak (h : MeasureEquation b m) (hb : b.Cutoff)
    (hm : ∀ t, 0 ≤ t → HasEnergy (m t)) (hM : ∀ t, 0 ≤ t → temperature (m t) ≤ M) :
    MaxwellWeak b m M := by
  refine ⟨h.prob,hm,hM,?_⟩
  intro ψ C hψ t ht
  have hi : IntervalIntegrable (fun s => weakRate b (m s) ψ) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (h.weak_continuous hb hψ).mono Icc_subset_Ici_self
  refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s => meanTest (m s) ψ) ht ?_ ?_ hi⟩
  · exact fun s hs => (h.weak_derivative hb hψ hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  exact fun s hs => (h.weak_derivative hb hψ hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)

theorem MaxwellWeak.continuous (h : MaxwellWeak b m M) (hψ : TestBound ψ C) (hT : 0 ≤ T) :
    ContinuousOn (fun t => meanTest (m t) ψ) (Icc 0 T) := by
  have hi := intervalIntegral.continuousOn_primitive_interval'
    (h.equation hψ T hT).1 left_mem_uIcc
  rw [uIcc_of_le hT] at hi
  refine ((continuousOn_const (c := meanTest (m 0) ψ)).add hi).congr ?_
  intro t ht
  simp only [(h.equation hψ t ht.1).2,add_sub_cancel]

theorem MaxwellWeak.hasDerivAt (h : MaxwellWeak b m M) (hψ : TestBound ψ C)
    (hc : ContinuousOn (fun t => weakRate b (m t) ψ) (Ioi 0)) (ht : 0 < t) :
    HasDerivAt (fun s => meanTest (m s) ψ) (weakRate b (m t) ψ) t := by
  have hd := intervalIntegral.integral_hasDerivAt_right (h.equation hψ t ht.le).1
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hc.continuousAt (Ioi_mem_nhds ht))
  refine (hd.const_add (meanTest (m 0) ψ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [(h.equation hψ s (le_of_lt hs)).2,add_sub_cancel]

theorem MaxwellWeak.rate_limit (h : MaxwellWeak b m M) (hb : b.Folded)
    (hψ : TestBound ψ C) :
    TendstoUniformlyOn (fun ε t => weakRate (angleCut b ε) (m t) ψ)
      (fun t => weakRate b (m t) ψ) (𝓝[>] (0:ℝ)) (Ioi (0:ℝ)) := by
  have hl : Tendsto (fun ε => 12*C*M*angleTail b ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (angleTail_limit hb).const_mul (12*C*M)
  have hh : Curvature ψ C := hψ.second
  refine Metric.tendstoUniformlyOn_iff.mpr (fun r hr => ?_)
  filter_upwards [hl.eventually (gt_mem_nhds hr)] with ε he t ht
  haveI := h.prob t (le_of_lt ht)
  rw [dist_eq_norm]
  refine (hh.rate_error hψ.smooth hb (angleCut_le b ε) (h.energy t (le_of_lt ht))).trans_lt
    (lt_of_le_of_lt ?_ he)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.bound _ (le_of_lt ht))
    (mul_nonneg (by norm_num) hψ.nonneg)) (angleTail_nonneg b ε)

end FengWangKac.Boltzmann
