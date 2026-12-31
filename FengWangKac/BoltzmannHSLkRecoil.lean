import FengWangKac.BoltzmannHSLkJensen

/-! # Second-order recoil control by the smaller of the incoming energies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


def test (n : ℕ) (s : ℝ) (v : Velocity) := shape n s (linearEnergy v)

def mixed (n : ℕ) (s c x y : ℝ) :=
  shape n s (average c x y) + shape n s (average c y x) -
    (shape n s x + shape n s y)

theorem test_eq (n : ℕ) (s : ℝ) (v : Velocity) :
    test n s v = shape n s (bracket v ^ 2) := by
  rw [test, bracket_sq]
  rfl

theorem mixed_swap (n : ℕ) (s c x y : ℝ) : mixed n s c y x = mixed n s c x y := by
  unfold mixed
  ring

theorem mixed_order (h : Relaxation.Order p X Y) (n : ℕ) (s c : ℝ) :
    mixed n s c (linearEnergy p.1) (linearEnergy p.2) = mixed n s c (X^2) (Y^2) := by
  rcases h.coords with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [bracket_sq, bracket_sq]
  · rfl
  exact mixed_swap _ _ _ _ _

theorem positive_energies (h : Relaxation.Order p X Y) (σ : Direction) :
    linearEnergy (outgoing p σ).1 ∈ Ioc 0 (2 * X^2) ∧
      linearEnergy (outgoing p σ).2 ∈ Ioc 0 (2 * X^2) := by
  have ht := within_total (split_outgoing p σ)
  have hX : total p ≤ 2 * X^2 := by
    linarith only [h.total, pow_le_pow_left₀ h.small.le h.le 2]
  exact ⟨⟨linearEnergy_pos _, ht.1.2.trans hX⟩, ⟨linearEnergy_pos _, ht.2.2.trans hX⟩⟩

theorem reflected_recoil (hs : 0 ≤ s) (h : Relaxation.Order p X Y)
    (n : ℕ) (σ : Direction) :
    mirrorSum (pairSum (test n s)) p σ ≤
      2 * mixed n s (cosine p σ) (X^2) (Y^2) +
      2 * (bound n * shape n s (X^2) / (X^2)^2) *
        (speed p ^ 2 * Y^2 * width p σ) := by
  have hf := split_pair (split_outgoing p σ) (Relaxation.forward p σ)
  have hb := split_pair (split_outgoing p (mirror (incoming p) σ))
    ((Relaxation.backward p σ).trans (sub_eq_add_neg _ _))
  rw [neg_div, ← sub_eq_add_neg, sub_neg_eq_add] at hb
  have hp := positive_energies h σ
  have hq := positive_energies h (mirror (incoming p) σ)
  rw [hf.1, hf.2] at hp
  rw [hb.1, hb.2] at hq
  have hx := pow_pos h.large 2
  have h₁ := reflected_shape hs hx n hp.1 hq.1
  have h₂ := reflected_shape hs hx n hq.2 hp.2
  have hk : (Relaxation.kick p σ / 2)^2 ≤ speed p^2 * Y^2 * width p σ := by
    linarith only [h.transverse σ]
  have ht := mul_le_mul_of_nonneg_left hk
    (div_nonneg (mul_pos (bound_pos n) (shape_pos hs hx n)).le (sq_nonneg (X ^ 2)))
  rw [← mixed_order h]
  simp only [mixed,mirrorSum,pairSum,test,hf.1,hf.2,hb.1,hb.2]
  linarith only [h₁,h₂,ht]

theorem mixed_nonpos (hs : 0 ≤ s) (h : Relaxation.Order p X Y)
    (n : ℕ) (σ : Direction) :
    mixed n s (cosine p σ) (X ^ 2) (Y ^ 2) ≤ 0 :=
  sub_nonpos.mpr (mixed_shape hs (pow_pos h.large 2) (pow_pos h.small 2)
    (abs_cosine p σ) n)

theorem mixed_negative (hs : 0 ≤ s) (h : Relaxation.Order p X Y) (hxy : 2 * Y ≤ X)
    (n : ℕ) (σ : Direction) :
    2 * mixed n s (cosine p σ) (X ^ 2) (Y ^ 2) ≤
      -(shape n s (X ^ 2) / 4) * width p σ := by
  have hle : 4 * Y ^ 2 ≤ X ^ 2 := by
    linarith only [pow_le_pow_left₀ (mul_nonneg zero_le_two h.small.le) hxy 2]
  have he := disparate hs (pow_pos h.large 2) (pow_pos h.small 2) hle (abs_cosine p σ) n
  unfold mixed width
  linarith only [he]

end Continuation.Uniform
end FengWangKac.Boltzmann
