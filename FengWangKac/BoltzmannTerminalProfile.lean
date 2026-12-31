import FengWangKac.BoltzmannTerminalCap

/-! # Normalization of the compactly perturbed Gaussian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

theorem shifted_test (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) (d : ℝ) :
    ∃ M, TestBound (fun v => d + g v) M := by
  obtain ⟨M,h⟩ := test_bound hg hc
  have he : fderiv ℝ (fun v => d + g v) = fderiv ℝ g := funext fun v => fderiv_const_add d
  have hu : M ≤ ‖d‖ + M := le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨‖d‖ + M,h.nonneg.trans hu,contDiff_const.add hg,fun v =>
    (norm_add_le _ _).trans (add_le_add le_rfl (h.value v)),?_,?_⟩
  · rw [he]
    exact fun v => (h.first v).trans hu
  rw [he]
  exact fun v => (h.second v).trans hu

theorem admissible (ha : 0 < a) (hd : 0 < d) (hf : ContDiff ℝ 2 f)
    (hl : ∀ v, d ≤ relativeProfile a f v) (n : ℕ) :
    let g := clipped a d n f
    let Z := ∫ v, g v
    0 < Z ∧ ∃ L, RegularSlice (fun v => g v / Z) a (d/Z) L := by
  intro g Z
  obtain ⟨hc,hk⟩ := part_smooth ha hf hl n
  have hm := thermal_density ha 0
  have hi : Integrable g := by
    refine (hm.integrable.mul_const (d+((n:ℝ)+1))).mono'
      ((continuous_thermal _ _).mul (continuous_const.add hc.continuous)).aestronglyMeasurable ?_
    filter_upwards with v
    obtain ⟨hv,_,hu⟩ := clipped_bounds ha (hl v) n
    rw [Real.norm_of_nonneg ((mul_pos (hm.pos v) hd).le.trans hv)]
    exact hu
  have hz : 0 < Z := by
    have he := integral_mono (hm.integrable.mul_const d) hi
      (fun v => (clipped_bounds ha (hl v) n).1)
    rw [integral_mul_const,hm.mass,one_mul] at he
    exact hd.trans_le he
  have he : relativeProfile a (fun v => g v / Z) =
      (fun v => d/Z + part a d n f v / Z) := by
    funext v
    rw [relativeProfile,div_right_comm]
    change thermal a 0 v * (d + part a d n f v) / thermal a 0 v / Z = _
    rw [mul_div_cancel_left₀ _ (hm.pos v).ne',add_div]
  have hj : HasCompactSupport (fun v => part a d n f v / Z) := by
    simp only [div_eq_mul_inv]
    exact hk.mul_right
  obtain ⟨M,hM⟩ := shifted_test (hc.div_const Z) hj (d/Z)
  refine ⟨hz,M,ha,div_pos hd hz,?_,?_,by rw [he]; exact hM⟩
  · rw [integral_div]
    exact div_self hz.ne'
  rw [he]
  exact fun v => le_add_of_nonneg_right (div_nonneg (part_bounds (hl v) n).1 hz.le)

end Continuation.Terminal
end FengWangKac.Boltzmann
