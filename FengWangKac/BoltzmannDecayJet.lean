import FengWangKac.BoltzmannDecayWeight

/-! # Weighted derivatives and local translations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform polynomial envelope on all derivatives up to the given order.
The derivative space changes at each step. -/
def Jet (k : ℕ) : ℕ → {U : Type} → [NormedAddCommGroup U] → [NormedSpace ℝ U] →
    (Velocity → U) → ℝ → Prop
  | 0, _, _, _, F, L => Continuous F ∧ ∀ v, ‖F v‖ ≤ L * tail k v
  | n+1, _, _, _, F, L => Differentiable ℝ F ∧ (∀ v, ‖F v‖ ≤ L * tail k v) ∧
      Jet k n (fderiv ℝ F) L

variable {P : Velocity → E}

theorem Jet.value (h : Jet k m P L) (v : Velocity) : ‖P v‖ ≤ L * tail k v := by
  cases m with
  | zero => rw [Jet] at h; exact h.2 v
  | succ n => rw [Jet] at h; exact h.2.1 v

theorem Jet.nonneg (h : Jet k m P L) : 0 ≤ L :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.value 0)) (tail_pos k 0)

theorem Jet.continuous (h : Jet k m P L) : Continuous P := by
  cases m with
  | zero => rw [Jet] at h; exact h.1
  | succ n => rw [Jet] at h; exact h.1.continuous

theorem Jet.derivative (h : Jet k (m+1) P L) : Jet k m (fderiv ℝ P) L := by
  rw [Jet] at h
  exact h.2.2

theorem Jet.smooth (h : Jet k (m+1) P L) : Differentiable ℝ P := by
  rw [Jet] at h
  exact h.1

def translate (x : Velocity) (P : Velocity → E) (v : Velocity) := P (v+x)

def inc (x : Velocity) (P : Velocity → E) (v : Velocity) := P (v+x) - P v

theorem translate_derivative (x : Velocity) (P : Velocity → E) :
    fderiv ℝ (translate x P) = translate x (fderiv ℝ P) := by
  funext v
  exact fderiv_comp_add_right x

theorem translate_smooth (x : Velocity) (hd : Differentiable ℝ P) :
    Differentiable ℝ (translate x P) :=
  hd.comp (differentiable_id.add_const x)

theorem inc_derivative (x : Velocity) (hd : Differentiable ℝ P) :
    fderiv ℝ (inc x P) = inc x (fderiv ℝ P) := by
  funext v
  change fderiv ℝ (fun w => translate x P w - P w) v = _
  rw [fderiv_fun_sub (translate_smooth x hd v) (hd v),translate_derivative]
  rfl

theorem inc_smooth (x : Velocity) (hd : Differentiable ℝ P) :
    Differentiable ℝ (inc x P) :=
  (translate_smooth x hd).sub hd

theorem Jet.local_bound (h : Jet k m P L) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    ‖P (v+x)‖ ≤ L * 2^k * tail k v :=
  (h.value _).trans ((mul_le_mul_of_nonneg_left (tail_local k hx v) h.nonneg).trans_eq
    (mul_assoc _ _ _).symm)

theorem Jet.increment (h : Jet k (m+1) P L) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    ‖inc x P v‖ ≤ L * 2^k * ‖x‖ * tail k v := by
  have hh := (convex_closedBall v (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => h.smooth w) (C := L * 2^k * tail k v) (fun w hw => by
      rw [Metric.mem_closedBall,dist_eq_norm] at hw
      simpa only [show v + (w-v) = w by abel] using h.derivative.local_bound hw v)
    (Metric.mem_closedBall_self zero_le_one)
    (by simpa [Metric.mem_closedBall,dist_eq_norm] using hx :
      v+x ∈ Metric.closedBall v (1:ℝ))
  rw [add_sub_cancel_left] at hh
  exact hh.trans_eq (by ring)

end Decay

end FengWangKac.Boltzmann
