import FengWangKac.BoltzmannHSExRatio

/-! # Outgoing energy on nearly coincident velocities

When the relative speed is small, either postcollisional energy is
bounded by the larger incoming energy plus half the smaller one.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

/-- Energy ceiling for an ordered pair, with `Y ≤ X`. -/
def ceiling (r X Y : ℝ) := X^2 + if r ≤ 1/2 then Y^2/2 else Y^2

theorem ceiling_nonneg (r X Y : ℝ) : 0 ≤ ceiling r X Y := by
  unfold ceiling
  split <;> positivity

theorem small_kick (h : Relaxation.Order p X Y) (hr : speed p ≤ 1/2) (σ : Direction) :
    |Relaxation.kick p σ| ≤ Y^2 := by
  have hw : width p σ ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hh := (h.transverse σ).trans
    (mul_le_of_le_one_right (by positivity) hw)
  have hi := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (speed_nonneg p) hr 2) (sq_nonneg Y)
  have hj := one_le_pow₀ (n := 2) h.lower
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [sq_abs]
  linarith only [hh,hi,mul_le_mul_of_nonneg_right hj (sq_nonneg Y)]

theorem average_cap (hx : x ≤ R) (hy : y ≤ R) (hc : |c| ≤ 1) :
    average c x y ≤ R := by
  have hp : 0 ≤ (1+c)/2 := by linarith only [(abs_le.mp hc).1]
  have hq : 0 ≤ (1-c)/2 := by linarith only [(abs_le.mp hc).2]
  unfold average
  linarith only [mul_le_mul_of_nonneg_left hx hp,mul_le_mul_of_nonneg_left hy hq]

theorem outgoing_cap (h : Relaxation.Order p X Y) (σ : Direction) :
    linearEnergy (outgoing p σ).1 ∈ Icc 0 (ceiling (speed p) X Y) ∧
    linearEnergy (outgoing p σ).2 ∈ Icc 0 (ceiling (speed p) X Y) := by
  have ht := split_outgoing p σ
  have hb := within_total ht
  unfold ceiling
  split_ifs with hr
  · have hk := abs_le.mp (small_kick h hr σ)
    have hy := pow_le_pow_left₀ h.small.le h.le 2
    have he : linearEnergy p.1 ≤ X^2 ∧ linearEnergy p.2 ≤ X^2 := by
      rw [show linearEnergy p.1 = bracket p.1 ^ 2 from (bracket_sq _).symm,
        show linearEnergy p.2 = bracket p.2 ^ 2 from (bracket_sq _).symm]
      rcases h.coords with ⟨hx,hy'⟩ | ⟨hx,hy'⟩
      · rw [← hx,← hy']
        exact ⟨le_rfl,hy⟩
      rw [← hx,← hy']
      exact ⟨hy,le_rfl⟩
    have hf := split_pair ht (Relaxation.forward p σ)
    refine ⟨⟨hb.1.1,?_⟩,⟨hb.2.1,?_⟩⟩
    · linarith only [hf.1,average_cap he.1 he.2 (abs_cosine p σ),hk.2]
    linarith only [hf.2,average_cap he.2 he.1 (abs_cosine p σ),hk.1]
  rw [← h.total]
  exact hb

theorem mirror_cap (h : Relaxation.Order p X Y) (n : ℕ) (σ : Direction) :
    mirrorSum (pairSum (power (n+2))) p σ ≤
      2 * curvature n * (ceiling (speed p) X Y)^n *
        (speed p^2 * X^2 * width p σ) := by
  have hf := split_pair (split_outgoing p σ) (Relaxation.forward p σ)
  have hb := split_pair (split_outgoing p (mirror (incoming p) σ))
    ((Relaxation.backward p σ).trans (sub_eq_add_neg _ _))
  rw [neg_div,← sub_eq_add_neg,sub_neg_eq_add] at hb
  have hp := outgoing_cap h σ
  have hq := outgoing_cap h (mirror (incoming p) σ)
  rw [hf.1,hf.2] at hp
  rw [hb.1,hb.2] at hq
  have hw := width_nonneg p σ
  have hy := pow_le_pow_left₀ h.small.le h.le 2
  have hc := curvature_pos n
  have hk : (Relaxation.kick p σ/2)^2 ≤ speed p^2 * X^2 * width p σ := by
    linarith only [h.transverse σ,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (sq_nonneg (speed p))) hw]
  simp only [mirrorSum,pairSum,power_eq,hf.1,hf.2,hb.1,hb.2]
  refine (two_powers n (linearEnergy_pos _).le (linearEnergy_pos _).le
    (abs_cosine p σ) hp.1 hq.1 hp.2 hq.2).trans
      (mul_le_mul_of_nonneg_left hk ?_)
  have := ceiling_nonneg (speed p) X Y
  positivity

end FengWangKac.Boltzmann.Continuation.Exponential
