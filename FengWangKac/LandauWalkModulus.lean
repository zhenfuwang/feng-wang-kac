import FengWangKac.LandauWalkRateBound

/-! # Space and time moduli with a single vanishing grid error -/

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

theorem Mesh.increment (p : Mesh 𝓜 B T f) {j : ℕ} (hj : j < p.length) (x : Velocity) :
    p.u (j+1) x - p.u j x = p.dt * rate 𝓜 p.dt (p.u j) x := by
  rw [p.advance j hj,rate,mul_div_cancel₀ _ p.positive.ne']

theorem time_modulus (𝓜 : Model R) (h : Start R B T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Mesh 𝓜 B T f) (s t : ℝ), 0 ≤ s → s ≤ t →
      ∀ x, |p.curve s x - p.curve t x| ≤ C*((t-s) + p.dt) := by
  obtain ⟨C,hC,hc⟩ := rate_bound 𝓜 h
  refine ⟨C,hC,?_⟩
  intro p s t hs hst x
  have he {k} (_ : p.index s ≤ k) (hk : k < p.index t) :
      dist (p.u k x) (p.u (k+1) x) ≤ p.dt*C := by
    have hh := hk.trans_le (p.index_le t)
    rw [dist_comm,Real.dist_eq,p.increment hh,abs_mul,abs_of_pos p.positive]
    exact mul_le_mul_of_nonneg_left (hc p k hh.le x) p.positive.le
  have hb := dist_le_Ico_sum_of_dist_le (f := fun k => p.u k x)
    (d := fun _ => p.dt*C) (p.index_mono hst) he
  rw [Real.dist_eq,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,← mul_assoc,mul_comm _ C] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (p.elapsed hs hst) hC.le)

theorem modulus (𝓜 : Model R) (h : Start R B T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Mesh 𝓜 B T f) (s t : ℝ), 0 ≤ s → 0 ≤ t →
      ∀ x y, |p.curve s x - p.curve t y| ≤ C * dist (s,x) (t,y) + C*p.dt := by
  obtain ⟨A,hA,ha⟩ := time_modulus 𝓜 h
  obtain ⟨K,hK,hk⟩ := uniform_bounds 𝓜 h 1
  refine ⟨A+3*K,by positivity,?_⟩
  intro p s t hs ht x y
  have ht' : |p.curve s x - p.curve t x| ≤ A * (dist s t + p.dt) := by
    rcases le_total s t with he|he
    · rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr he)]
      exact ha p s t hs he x
    rw [abs_sub_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr he)]
    exact ha p t s ht he x
  have hx : |p.curve t x - p.curve t y| ≤ 3*K*dist x y := by
    rw [dist_eq_norm]
    exact (hk p _ (p.index_le t)).lip (p.curve_data t).smooth (I := []) (by simp) x y
  refine (abs_sub_le _ (p.curve t x) _).trans ((add_le_add ht' hx).trans ?_)
  rw [Prod.dist_eq]
  nlinarith [p.positive,mul_nonneg hA.le (sub_nonneg.mpr (le_max_left (dist s t) (dist x y))),
    mul_nonneg hK.le (sub_nonneg.mpr (le_max_right (dist s t) (dist x y)))]

end Walk

end Landau

end FengWangKac
