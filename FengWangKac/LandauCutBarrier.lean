import FengWangKac.LandauCutMaximum

/-! # A weighted comparison principle allowing equality at the initial time -/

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

theorem barrier (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hp : ∀ y, 0 < ψ y) (hq : Continuous ψ) (hd : 0 ≤ d) (hk : 0 ≤ K)
    (he : ∀ r ∈ Icc 0 T, ∀ y, R < ‖y‖ → u r y ≤ K*ψ y)
    (hi : ∀ y, u 0 y ≤ K*ψ y)
    (ha : ∀ t ∈ Ioc 0 T, ∀ x, ∀ M > K, (∀ y, u t y ≤ M*ψ y) → u t x = M*ψ x →
      ∃ L : ℝ, HasDerivWithinAt (fun r => u r x) L (Icc 0 T) t ∧ L < d*u t x)
    (hs : s ∈ Icc 0 T) (v : Velocity) : u s v ≤ exp (d*s)*K*ψ v := by
  have hz : ContinuousOn (Function.uncurry (rescale u ψ d)) (Icc 0 T ×ˢ univ) :=
    (((show Continuous (fun p : ℝ × Velocity => exp (-d*p.1)) by fun_prop).continuousOn).mul
      hc).div (hq.comp continuous_snd).continuousOn (fun _ _ => (hp _).ne')
  have hb (r) (hr : r ∈ Icc 0 T) : K ≤ exp (d*r)*K :=
    le_mul_of_one_le_left hk (one_le_exp_iff.mpr (mul_nonneg hd hr.1))
  have ho (r) (hr : r ∈ Icc 0 T) (x) (hx : R < ‖x‖) : rescale u ψ d r x ≤ K :=
    (rescale_le (hp x)).mpr ((he r hr x hx).trans (mul_le_mul_of_nonneg_right
      (hb r hr) (hp x).le))
  have h₀ (x) : rescale u ψ d 0 x ≤ K := (rescale_le (hp x)).mpr (by simpa using hi x)
  rw [← rescale_le (hp v)]
  by_contra! h
  obtain ⟨t,ht,x,hx,hm⟩ := cylinder_max hz ho h₀ hs h
  let m := rescale u ψ d t x
  have ht' := Ioc_subset_Icc_self ht
  have hM : K < exp (d*t)*m := (hb t ht').trans_lt (mul_lt_mul_of_pos_left hx (exp_pos _))
  have eq : u t x = exp (d*t)*m*ψ x := (rescale_eq (hp x)).mp rfl
  have hw (r) (hr : r ∈ Icc 0 T) (y) : u r y ≤ exp (d*r)*m*ψ y :=
    (rescale_le (hp y)).mp (hm r hr y)
  obtain ⟨L,hL,hl⟩ := ha _ ht x _ hM (hw _ ht') eq
  have hj := (((hasDerivAt_id' t).const_mul d).exp.mul_const m).mul_const (ψ x)
  have hu := time_max ht (hL.sub hj.hasDerivWithinAt) (fun r hr => by
    change u r x - exp (d*r)*m*ψ x ≤ u t x - exp (d*t)*m*ψ x
    rw [eq,sub_self]
    exact sub_nonpos.mpr (hw _ hr _))
  rw [eq] at hl
  linarith only [hu,hl]

end Cut

end Landau

end FengWangKac
