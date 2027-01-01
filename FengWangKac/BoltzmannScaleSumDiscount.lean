import FengWangKac.BoltzmannScaleSumWindows

/-! # A weighted series test for the lower average and an almost everywhere lemma -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}

variable {Y₀ : ℕ → ℝ} {G₀ : ℕ → ℝ → ℝ}

/-- A lower bound on every late partial sum forces divergence after
multiplication by any decreasing nonnegative nonsummable weight. -/
theorem sparse (hW : ∀ i, 0 ≤ W i) (ha : Antitone W) (hd : ¬ Summable W)
    (hy : ∀ i, 0 ≤ Y₀ i) (hs : Summable (fun i => W i*Y₀ i)) (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop, ∑ i ∈ Finset.range n, Y₀ i ≤ δ*n := by
  by_contra h
  rw [not_frequently] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let D : ℕ → ℝ := fun n => δ*n-∑ i ∈ Finset.range n, Y₀ i
  have hn : ∀ n ≥ N, D n ≤ 0 := fun n hn => sub_nonpos.mpr (lt_of_not_ge (hN n hn)).le
  let F : ℕ → ℝ := fun n => δ*(∑ i ∈ Finset.range n, W i) -
    ∑ i ∈ Finset.range n, W i*Y₀ i
  let C := F N-W N*D N
  have hh : ∀ n ≥ N, F n ≤ C + W n * D n := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => simp [C]
    | succ n h ih =>
      have he : F (n+1) = F n + W n*(D (n+1)-D n) := by
        simp only [F,D,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
        ring
      rw [he]
      have hm := mul_le_mul_of_nonpos_right (ha (Nat.le_succ n)) (hn _ (Nat.le_succ_of_le h))
      linarith only [ih,hm]
  let V := ∑' i, W i*Y₀ i
  apply hd
  refine summable_of_sum_range_le hW
    (c := max ((C+V)/δ) (∑ i ∈ Finset.range N, W i)) fun n => ?_
  rcases le_total n N with h|h
  · exact le_max_of_le_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) (fun i _ _ => hW i))
  have h₁ : F n ≤ C := (hh n h).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hW _) (hn n h)))
  have h₂ : ∑ i ∈ Finset.range n, W i * Y₀ i ≤ V :=
    hs.sum_le_tsum _ (fun i _ => mul_nonneg (hW i) (hy i))
  refine le_max_of_le_left ((le_div_iff₀' hδ).mpr ?_)
  unfold F at h₁
  linarith only [h₁,h₂]

theorem summable_ae (hi : ∀ i, Expected μ (G₀ i) (Y₀ i))
    (hn : ∀ i t, 0 ≤ G₀ i t) (hs : Summable Y₀) :
    ∀ᵐ t ∂μ, Summable (fun i => G₀ i t) := by
  have ht : Summable (fun i => ∫ t, G₀ i t ∂μ) := Summable.of_nonneg_of_le
    (fun i => integral_nonneg (hn i)) (fun i => (hi i).le) hs
  have hm (i) : AEMeasurable (fun t => ENNReal.ofReal (G₀ i t)) μ :=
    (hi i).integrable.aemeasurable.ennreal_ofReal
  have hh : (∫⁻ t, ∑' i, ENNReal.ofReal (G₀ i t) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [fun n => (ofReal_integral_eq_lintegral_ofReal (hi n).integrable
      (.of_forall (hn n))).symm]
    exact ht.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hh] with t he
  have hs' : Summable (fun n => ((G₀ n t).toNNReal : ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp he.ne
  simpa only [Real.coe_toNNReal _ (hn _ _)] using hs'

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
