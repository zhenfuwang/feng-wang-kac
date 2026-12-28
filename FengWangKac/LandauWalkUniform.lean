import FengWangKac.LandauWalkMesh

/-! # Bounds independent of the time grid at every spatial order -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}

theorem Mesh.time_le (p : Mesh 𝓜 B T f) {j : ℕ} (hj : j ≤ p.length) :
    (j:ℝ)*p.dt ≤ T :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) p.positive.le).trans p.horizon

theorem uniform (𝓜 : Model R) (h : Start R B T f) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Mesh 𝓜 B T f) (j : ℕ), j ≤ p.length →
      ∀ x, ‖bundle n (p.u j) x‖ ≤ K := by
  induction n with
  | zero =>
    refine ⟨B + growth B,add_pos h.level (growth_pos h.level),?_⟩
    intro p j hj x
    rw [bundle_base]
    exact (p.capped hj).bound x
  | succ n ih =>
    obtain ⟨L,hL,hl⟩ := ih
    obtain ⟨A,hA,ha⟩ := h.support.bound h.smooth (n+1)
    obtain ⟨C,hC,hc⟩ := step_growth 𝓜 n h.level hL
    refine ⟨exp (C*T)*A,by positivity,?_⟩
    intro p j hj x
    have he (k : ℕ) (hk : k ≤ p.length) :
        ∀ y, ‖bundle (n+1) (p.u k) y‖ ≤ exp (C*(k*p.dt))*A := by
      induction k with
      | zero => simpa [p.initial] using ha
      | succ k hi =>
        intro y
        have hm := hi (Nat.le_of_succ_le hk)
        rw [p.advance k hk]
        refine (hc _ _ _ (p.active hk) p.positive.le p.size (hl p k (Nat.le_of_succ_le hk))
          hm y).trans ?_
        have hz : 1+C*p.dt ≤ exp (C*p.dt) := by
          rw [add_comm]
          exact Real.add_one_le_exp _
        refine (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ exp (C*(k*p.dt))*A)).trans_eq ?_
        rw [← mul_assoc,← exp_add,Nat.cast_succ]
        congr 2
        ring
    exact (he j hj x).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (p.time_le hj) hC.le)) hA.le)

theorem uniform_word (𝓜 : Model R) (h : Start R B T f) (I : Word) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Mesh 𝓜 B T f) (j : ℕ), j ≤ p.length →
      ∀ x, |partialD I (p.u j) x| ≤ K := by
  obtain ⟨K,hK,hk⟩ := uniform 𝓜 h I.length
  exact ⟨K,hK,fun p j hj x => (component (I := I) le_rfl _ _).trans (hk p j hj x)⟩

end Walk

end Landau

end FengWangKac
