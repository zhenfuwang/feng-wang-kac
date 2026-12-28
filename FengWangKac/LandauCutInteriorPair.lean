import FengWangKac.LandauCutBlendGrowth
import FengWangKac.LandauCutInterior

/-! # Interior differential inequalities with only zeroth-order control in the tail -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem LocalDecay.weaken (h : LocalDecay r n N A f) (ha : 0 < A)
    (hr : s ≤ r) (hi : k₀ ≤ n) (hj : j₀ ≤ N) : LocalDecay s k₀ j₀ A f :=
  fun I hh x hx => (h I (hh.trans hi) x (hx.trans hr)).trans
    (mul_le_mul_of_nonneg_left (weight_anti hj x) ha.le)

theorem LocalDecay.square (h : LocalDecay r n N A f) (hx : ‖x‖ ≤ r) :
    orderedSquare n f x ≤ 3^n*A^2 * weight (N+N) x :=
  square_bound fun I hi => h I hi.le x hx

theorem interior_pair (hn : 0 < n) (hi : 3 ≤ m₀) (hm : 0 < M) (hK : 0 < K)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ H : ℝ, 0 < H ∧ ∀ ⦃ε R r B f x S⦄, 0 < ε → 1 ≤ r → 2*r ≤ R → Data (2*R) B f →
      Frame ε f x S → Coercive c x S → First ε f C → Bounded f K →
      LocalDecay (8*r) n m₀ M f → ‖x‖ ≤ 2*r →
      Dissipates n m₀ H 1 S f (rhs ε R f) x ∧ Dissipates (n+1) m₀ H 1 S f (rhs ε R f) x := by
  obtain ⟨A,ha,h⟩ := interior_entry n hm hK
  obtain ⟨H,hH,hh⟩ := uniform_dissipation hn ha hm hC hc
  obtain ⟨D,hD,hd⟩ := uniform_dissipation (Nat.succ_pos n) ha hm hC hc
  refine ⟨H+D,by positivity,?_⟩
  intro ε R r B f x S he hr hR hf hS hs hh' hb hp hx
  have hr' : 1 ≤ 2*r := by linarith
  have hR' := hr'.trans hR
  have hR₀ := zero_lt_one.trans_le hR'
  have hi' : LocalDecay (4*(2*r)) n 3 M f := hp.weaken hm (by linarith) le_rfl hi
  have hj : EntryBounds (n+1) A ε f x := fun i j I hi =>
    h he (by positivity) hr' hf.support hf.smooth hb hi' i j I hi x hx
  have hx' : ‖x‖ ≤ 8*r := by linarith
  have hk : Prior (n+1) m₀ M f x := fun I hi => hp I (by omega) x hx'
  rw [← bernsteinCutoff_one hR₀ (hx.trans hR)]
  exact ⟨(hh he hR' hf hS hs hh' (fun I hi => hk I (by omega))
    (fun i j I hi => hj i j I (by omega))).mono (le_add_of_nonneg_right hD.le),
    (hd he hR' hf hS hs hh' hk hj).mono (le_add_of_nonneg_left hH.le)⟩

end Cut

end Landau

end FengWangKac
