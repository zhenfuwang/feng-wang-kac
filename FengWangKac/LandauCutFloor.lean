import FengWangKac.LandauCutLower

/-! # A uniform positive floor on any fixed velocity ball -/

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

theorem uniform_floor (hT : 0 < T) (hL : 0 < L) (hd : 0 < d) (hA : 0 < A)
    (r : ℝ) : ∃ R₀ > (0:ℝ), ∃ c > (0:ℝ), ∀ ⦃ε R B f u τ⦄, Solution ε R B T f u τ →
      R₀ ≤ R → TraceBound ε u τ L → Lower f R d A →
      ∀ t ∈ Icc 0 τ, ∀ x, ‖x‖ ≤ r → c ≤ u t x := by
  let k := dampingRate A L
  have hk : 0 < k := by unfold k dampingRate; positivity
  let R₀ := √(r^2+(k*T+1)/A)
  let m := -A*r^2-k*T
  have hp : d*exp (m-1) < d*exp m :=
    mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) hd
  refine ⟨R₀,by unfold R₀;positivity,d*exp m - d*exp (m-1),sub_pos.mpr hp,?_⟩
  intro ε R B f u τ hu hR ht hl t hs x hx
  have hh := hu.lower hL ht hd hA hl hs x
  have hc : -A*R^2 ≤ m-1 := by
    have he := (sqrt_le_iff.mp hR).2
    have ha := (div_le_iff₀ hA).mp (le_sub_left_of_add_le he)
    unfold m
    linarith
  have hm : d*exp m ≤ gaussianBarrier d A k t x := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply exp_le_exp.mpr
    exact sub_le_sub (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (norm_nonneg x) hx 2) (neg_nonpos.mpr hA.le))
      (mul_le_mul_of_nonneg_left (hs.2.trans hu.time.2) hk.le)
  change gaussianBarrier d A k t x - u t x ≤ _ at hh
  linarith only [hh,hm,mul_le_mul_of_nonneg_left (exp_le_exp.mpr hc) hd.le]

end Cut

end Landau

end FengWangKac
