import FengWangKac.BoltzmannPairLimitParticle

/-! # Per-particle collision statistics and the dissipation inequality -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

/-- Each unordered pair is counted once. Under a product law this statistic
integrates to one half of the usual pair expectation. -/
def statistic (J : Pair → ℝ) (V : Configuration n) :=
  (n:ℝ)⁻¹ * pairAverage J V

def mean (F : Configuration n → ℝ) (J : Pair → ℝ) :=
  ∫ V, F V * statistic J V

theorem constant_pairs (M : ℝ) :
    pairs (fun _ _ : Fin n => M) = ((n:ℝ)-1)*n*(M/2) := by
  have he := pair_projection (fun _ : Fin n => M/2)
  simp only [show M/2 + M/2 = M by ring,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at he
  rw [he]
  ring

theorem Test.statistic (ht : Test J M) (hn : 2 ≤ n) :
    Test (PairLimit.statistic J : Configuration n → ℝ) (M/2) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_,div_nonneg ht.nonneg zero_le_two,fun V => ?_⟩
  · unfold PairLimit.statistic pairAverage pairs
    exact measurable_const.mul (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ => by
        split
        · exact ht.measurable.comp (continuous_extract i j).measurable
        exact measurable_const))
  rw [PairLimit.statistic,pairAverage,← mul_assoc,← normalization,
    abs_mul,abs_of_pos (normalization_pos hn)]
  have hp := pairs_norm (P := fun i j => J (extract i j V)) (Q := fun _ _ => M)
    (fun i j _ => ht.bound _)
  rw [constant_pairs,Real.norm_eq_abs] at hp
  refine (mul_le_mul_of_nonneg_left hp (normalization_pos hn).le).trans_eq ?_
  have h₁ : (n:ℝ) ≠ 0 := by linarith
  have h₂ : (n:ℝ)-1 ≠ 0 := by linarith
  unfold normalization
  field_simp

theorem mean_eq (ht : Test J M) (hi : Integrable F) :
    mean F J = normalization n * pairs (fun i j => ∫ V, F V * J (extract i j V)) := by
  have he := pairAverage_integral (F := F) (K := J) (fun i j _ =>
    right_int hi (ht.measurable.comp (continuous_extract i j).measurable)
      (fun V => ht.bound (extract i j V)))
  unfold mean statistic
  simp_rw [mul_left_comm (F _) (n:ℝ)⁻¹,integral_const_mul,he.2,normalization,mul_assoc]

theorem dissipation_le (ht : Test H M) (hw : W.pair.Bounded K) (hn : 2 ≤ n)
    (hle : ∀ x, W x ≤ W' x) (hi : Integrable F)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (he : Equilibrium g) (hg : PositiveDensity g)
    (hf : FiniteProduction W' F g k) :
    mean F (observable W H) ≤ dissipation W' F g := by
  rw [mean_eq (ht.observable hw) hi,dissipation]
  exact mul_le_mul_of_nonneg_left (pairs_mono (fun i j h =>
    pair_le ht hw hle h.ne hi hp he hg (hf.pair i j h.ne))) (normalization_pos hn).le

end Continuation.PairLimit
end FengWangKac.Boltzmann
