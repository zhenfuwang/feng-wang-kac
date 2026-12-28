import FengWangKac.BoltzmannLongPolarNull

/-! # Almost-everywhere positivity of the symmetrically unfolded angular density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def symmetric (b : Angular) (c : ℝ) := (b c + b (-c))/2

theorem symmetric_measurable (b : Angular) : Measurable (symmetric b) :=
  (b.measurable.add (b.measurable.comp measurable_id.neg)).div_const _

theorem symmetric_nonneg (b : Angular) (c : ℝ) : 0 ≤ symmetric b c :=
  div_nonneg (add_nonneg (b.nonneg _) (b.nonneg _)) zero_le_two

theorem positive_angle (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∀ᵐ s : ℝ ∂volume, s ∈ Ioc (0:ℝ) (π/2) → 0 < b (cos s) := by
  have ha : ∀ᵐ s ∂angleMeasure b, 0 < b (cos s) := by
    refine (ae_withDensity_iff (b.measurable.comp measurable_cos).ennreal_ofReal).mpr ?_
    exact ae_of_all _ fun _ hn => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hn)
  have hm := ae_restrict_of_ae (s := Ioc (0:ℝ) (π/2)) ha
  rw [hb.marginal,ae_withDensity_iff hb.measurable.ennreal_ofReal] at hm
  rw [ae_restrict_iff' measurableSet_Ioc] at hm
  filter_upwards [hm] with s hs hx
  have ht := (mul_pos hb.lower_pos (Real.rpow_pos_of_pos hx.1 (-1-ν₀))).trans_le
    (hb.lower s hx)
  exact hs hx (ENNReal.ofReal_pos.mpr ht).ne'

theorem positive_pole (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∀ᵐ σ ∂surface, 0 ≤ dot pole σ → 0 < b (dot pole σ) := by
  let E := {s | ¬ (s ∈ Ioc (0:ℝ) (π/2) → 0 < b (cos s))}
  have hm : MeasurableSet E := by
    simp only [E,Classical.not_imp,not_lt,setOf_and]
    exact measurableSet_Ioc.inter (measurableSet_le (b.measurable.comp measurable_cos)
      measurable_const)
  have he : volume E = 0 := ae_iff.mp (positive_angle hb)
  filter_upwards [angle_null hm he,angle_null (measurableSet_singleton 0)
    (measure_singleton (0:ℝ))] with σ hs hz hv
  have ht : arccos (dot pole σ) ∈ Ioc 0 (π/2) :=
    ⟨(Real.arccos_nonneg _).lt_of_ne (Ne.symm hz),
      (Real.antitone_arccos hv).trans_eq arccos_zero⟩
  have hi := not_not.mp hs ht
  rwa [cos_arccos (abs_le.mp (abs_dot _ _)).1 (abs_le.mp (abs_dot _ _)).2] at hi

theorem dot_flip (σ τ : Direction) : dot σ (-τ) = -dot σ τ := by
  change ⟪(σ:Velocity),-(τ:Velocity)⟫_ℝ = _
  rw [inner_neg_right,dot]

theorem symmetric_positive (hb : PowerAngles b β ν₀ (π/2) l D) (e : Direction) :
    ∀ᵐ σ ∂surface, 0 < symmetric b (dot e σ) := by
  have hh : ∀ᵐ σ ∂surface, 0 < symmetric b (dot pole σ) := by
    filter_upwards [positive_pole hb,antipodal.quasiMeasurePreserving.ae (positive_pole hb)]
      with σ h₁ h₂
    rw [dot_flip] at h₂
    unfold symmetric
    refine div_pos ?_ two_pos
    rcases le_total 0 (dot pole σ) with h|h
    · exact add_pos_of_pos_of_nonneg (h₁ h) (b.nonneg _)
    exact add_pos_of_nonneg_of_pos (b.nonneg _) (h₂ (neg_nonneg.mpr h))
  obtain ⟨R,hR⟩ := move_axis e pole
  filter_upwards [(turn_preserving R).quasiMeasurePreserving.ae hh] with σ hσ
  have he : dot pole (turn R σ) = dot e σ := by
    change ⟪(pole:Velocity),R σ⟫_ℝ = _
    rw [← hR,R.inner_map_map]
    rfl
  rwa [he] at hσ

end LongTime

end FengWangKac.Boltzmann
