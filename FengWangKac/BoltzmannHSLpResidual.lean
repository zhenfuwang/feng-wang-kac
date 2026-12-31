import FengWangKac.BoltzmannHSLpAdd

/-! # Uniform consistency of the regularizing scheme on a bounded class of reference states -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Decay

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Scheme

variable (S : Scheme b γ f)

theorem angular_error (hg : Second (2*4) g M) (hn : ∀ v, 0 ≤ g v) (n : ℕ) :
    velocityL1 (collision (full (S.law n) (exponent γ n)) g g)
      (collision (full b (exponent γ n)) g g) ≤
      S.coefficient n * (mixedPrice S.extra γ M * (M * ∫ v, tail 8 v)) := by
  refine ((S.adds n).angular_distance S.base.folded S.first.folded hg hn
    (S.kinetic n) (S.range n).1.le).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Stability.price_le (S.kinetic n) S.soft (exponent_range S.below n).1.le hg.nonneg S.extra)
    (mul_nonneg hg.nonneg (integral_nonneg fun v => (tail_pos 8 v).le))) (S.range n).1.le

theorem residual (M : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g, Second (2*4) g M → (∀ v, 0 ≤ g v) →
      velocityL1 (collision (full (S.law n) (exponent γ n)) g g)
        (collision (full b γ) g g) ≤ ε := by
  have ht : Tendsto (exponent γ) atTop (𝓝[Ioc (-3:ℝ) (-2)] γ) :=
    tendsto_nhdsWithin_iff.mpr ⟨exponent_limit γ,Eventually.of_forall S.kinetic⟩
  have ha := S.small.mul_const (mixedPrice S.extra γ M * (M * ∫ v, tail 8 v))
  rw [zero_mul] at ha
  filter_upwards [ht.eventually (exponent_continuity S.base.folded S.soft M (half_pos hε)),
    ha.eventually (ge_mem_nhds (half_pos hε))] with n hk hn
  intro g hg hp
  have he := l1_triangle
    (hg.collision_int hg (S.first_law n).folded (S.kinetic n) (fun _ => le_rfl) le_rfl)
    (hg.collision_int hg S.base.folded S.soft (fun _ => le_rfl) le_rfl)
    (hg.collision_int hg S.base.folded (S.kinetic n) (fun _ => le_rfl) le_rfl)
  rw [velocityL1_comm (collision (full b γ) g g)] at he
  exact he.trans ((add_le_add ((S.angular_error hg hp n).trans hn) (hk g hg)).trans_eq
    (add_halves ε))

def priceCap (S : Scheme b γ f) (M : ℝ) := mixedPrice b γ M + mixedPrice S.extra γ M

theorem price_nonneg (hM : 0 ≤ M) : 0 ≤ S.priceCap M :=
  add_nonneg (mixedPrice_nonneg _ _ hM) (mixedPrice_nonneg _ _ hM)

theorem price_bound (hM : 0 ≤ M) (n : ℕ) :
    mixedPrice (S.law n) (exponent γ n) M ≤ S.priceCap M := by
  refine (Stability.price_le (S.kinetic n) S.soft (exponent_range S.below n).1.le hM _).trans ?_
  unfold priceCap mixedPrice
  rw [← add_mul,← mul_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (S.angle_bound n) (by positivity)) (weightPrice_nonneg γ)

theorem common_bound (hg : Second (2*4) g M) (hn : ∀ v, 0 ≤ g v) (n : ℕ) :
    MixedBound (full (S.law n) (exponent γ n)) g (S.priceCap M) := by
  intro h L hh
  exact (mixed hg hn (S.first_law n).folded (S.kinetic n) h L hh).trans
    (mul_le_mul_of_nonneg_right (S.price_bound hg.nonneg _) (integral_nonneg fun _ => abs_nonneg _))

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
