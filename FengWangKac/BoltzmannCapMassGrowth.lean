import FengWangKac.BoltzmannCapMassBarrier

/-! # Potential bounds from scale-localized cap growth -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

open LocalMass.Interior

def Growth (f : Velocity → ℝ) (a K m : ℝ) : Prop :=
  ∀ r, 0 < r → a ≤ r → r ≤ 1 → peak f r ≤ K*r^m

theorem sample_peak (hf : Density f) (hr : 0 < r) (x : Velocity) :
    sample (cap r) f x ≤ peak f r := by
  apply le_csSup _ (mem_range_self _)
  refine ⟨1,?_⟩
  rintro _ ⟨y,rfl⟩
  exact (le_abs_self _).trans (sample_unit hf (probe_cap hr) y)

theorem peak_le (h : ∀ x, sample (cap r) f x ≤ K) :
    peak f r ≤ K := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact h x

theorem sample_ball (hf : Density f) (hr : 0 < r) (x : Velocity) :
    sample (cap r) f x ≤ ∫ v in closedBall x r, f v := by
  rw [sample,← integral_indicator measurableSet_closedBall]
  apply integral_mono ((probe_cap hr).int hf x) (hf.integrable.indicator measurableSet_closedBall)
  intro v
  dsimp only
  by_cases hv : v ∈ closedBall x r
  · rw [indicator_of_mem hv]
    exact mul_le_of_le_one_left (hf.nonneg v) (cap_mem _ _).2
  rw [indicator_of_notMem hv,cap_zero hr (by
    rw [mem_closedBall,dist_eq_norm] at hv
    exact le_of_not_ge hv),zero_mul]

theorem peak_ball (hf : Density f) (hr : 0 < r) (x : Velocity) :
    (∫ v in closedBall x r, f v) ≤ 128*peak f r := by
  have h (y : Velocity) : sample (cone r) f y ≤ peak f r :=
    (integral_mono ((probe_cone hr).int hf y) ((probe_cap hr).int hf y)
      fun v => mul_le_mul_of_nonneg_right (cone_le_cap hr _) (hf.nonneg v)).trans
        (sample_peak hf hr y)
  simpa using cover (x := x) hf hr le_rfl zero_le_one
    (fun y _ => (one_mul _).trans_le (h y))

theorem Growth.ball (h : Growth f a K m) (hf : Density f) (hK : 1 ≤ K)
    (hm : 0 < m) (x : Velocity) : BallGrowth f x a (128*K) m := by
  intro R hR ha
  rcases le_total R 1 with hu|hu
  · exact (peak_ball hf hR x).trans ((mul_le_mul_of_nonneg_left
      (h _ hR ha hu) (by norm_num : (0:ℝ) ≤ 128)).trans_eq (mul_assoc _ _ _).symm)
  exact (setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans
    (hf.mass.trans_le (one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_rpow hu hm.le)))

def budget (K m κ : ℝ) := invCost (128*K) m κ + 1

theorem budget_pos (hK : 1 ≤ K) (hm : κ < m) : 0 < budget K m κ :=
  add_pos_of_nonneg_of_pos (invCost_nn (by linarith) hm) zero_lt_one

theorem Growth.exterior (h : Growth f a K m) (hf : Density f) (hK : 1 ≤ K)
    (hκ : 0 < κ) (hm : κ < m) (ha : 0 < a) (hu : a ≤ 1)
    (hs : a ≤ s) (x : Velocity) :
    Expected volume (outer f x κ s) (budget K m κ) :=
  outer_cost (h.ball hf hK (hκ.trans hm) x) hf (by linarith) hκ hm ha hu hs

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
