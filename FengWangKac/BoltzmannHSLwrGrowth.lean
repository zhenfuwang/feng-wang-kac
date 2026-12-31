import FengWangKac.BoltzmannHSLwrInitial

/-! # Uniform quadratic growth bound for truncated fourth moments -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

def growth (b : Angular) (I y t : ℝ) :=
  (y + (1+t)^2*(1+I^2)/4) * exp (2*angularCost b)

theorem growth_nonneg (hy : 0 ≤ ε) : 0 ≤ growth b I ε t := by
  unfold growth
  positivity

theorem growth_mono (hy : 0 ≤ s) (ht : s ≤ t) :
    growth b I K s ≤ growth b I K t := by
  have hu : (1+s)^2 ≤ (1+t)^2 := by gcongr
  unfold growth
  gcongr

theorem Chain.fourth_clipped (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (hn : 2 ≤ n) (ht : 0 ≤ t) (m : ℕ) :
    expect (Z n t) (mask m * quartic) ≤ n * growth b I (fourth f₀) t := by
  let G : Configuration n → ℝ := mask m * quartic
  let g := fun s => action b γ (Z n s) G
  let A := (n:ℝ) * ((1+t)^2*(1+I^2)/4)
  let B := (n:ℝ)*fourth f₀ + A
  let δ := (1+t)⁻¹
  let K := angularCost b * (2*δ)
  let y := fun s => expect (Z n s) G + A
  have hδ : 0 < δ := by unfold δ; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (fourth_nonneg hz.density)) hA
  have hK : 0 ≤ K := mul_nonneg (angularCost_nonneg _) (by positivity)
  obtain ⟨_,_,hw⟩ := hz.equation
  obtain ⟨_,hl⟩ := quartic_test n m
  have he s (hs : 0 ≤ s) := full_identity (hw n hn) (fun _ => hz.full_law hn)
    hz.first hz.soft hs hl.smooth (lip_of_test hl) hl.value
  have hgr : y t ≤ B * exp (K*t) := by
    refine integral_gronwall (g := g) ht hK (he t ht).1
      (fun s hs => add_nonneg (clipped_nonneg (hz.full_law hn hs.1) m) hA) ?_ ?_
    · intro s hs
      change expect (Z n s) G + A ≤ B + ∫ r in (0:ℝ)..s, g r
      have hd : expect (Z n s) G - expect (Z n 0) G =
          ∫ r in (0:ℝ)..s, g r := (he s hs.1).2
      rw [← hd]
      have h₀ : expect (Z n 0) G ≤ n*fourth f₀ := hz.fourth_initial h hn m
      unfold B
      linarith
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s hs
      refine (le_abs_self _).trans (le_trans (quartic_drift (hz.full_law hn hs.1.le)
        hz.first hz.soft hδ hn m) (le_of_eq ?_))
      unfold K y G A δ
      rw [inv_inv]
      field_simp
      ring
  refine (le_add_of_nonneg_right hA).trans (hgr.trans ?_)
  have hkt : K*t ≤ 2*angularCost b := by
    have hd : δ * t ≤ 1 := by
      rw [show δ = (1+t)⁻¹ from rfl,inv_mul_le_iff₀ (by positivity)]
      linarith
    unfold K
    linarith [mul_le_mul_of_nonneg_left hd (angularCost_nonneg b)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkt) hB).trans_eq ?_
  unfold B A growth
  ring

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
