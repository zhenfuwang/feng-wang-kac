import FengWangKac.BoltzmannPairs
import FengWangKac.BoltzmannOperator

/-! # The Kac jump generator with inverse partner count normalization -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}

def step (W : Rate) (i j : Fin n) (F : Configuration n → ℝ) (V : Configuration n) :=
  ∫ σ, W (extract i j V,σ) * (F (collide i j V σ) - F V) ∂surface

def master (W : Rate) (F : Configuration n → ℝ) (V : Configuration n) :=
  ((n:ℝ)-1)⁻¹ * pairs (fun i j => step W i j F V)

theorem step_eq (W : Rate) (h : i ≠ j) (F : Configuration n → ℝ) :
    step W i j F = (W.particle h).generator F := by
  funext V
  simp only [Jump.generator,Jump.move,Rate.particle_target]
  rfl

@[simp] theorem step_diagonal (W : Rate) (i : Fin n) (F : Configuration n → ℝ)
    (V : Configuration n) : step W i i F V = 0 := by simp [step,collide]

theorem step_swap (W : Rate) (i j : Fin n) (F : Configuration n → ℝ)
    (V : Configuration n) : step W j i F V = step W i j F V := by
  have ha : MeasurePreserving (turn (LinearIsometryEquiv.neg ℝ)) surface surface :=
    turn_preserving _
  unfold step
  rw [← ha.integral_comp' (fun σ => W (extract j i V,σ) * (F (collide j i V σ) - F V))]
  have he (σ : Direction) : W (extract j i V,-σ) = W (extract i j V,σ) :=
    W.exchange_eq (extract i j V,σ)
  have hh (σ : Direction) : turn (LinearIsometryEquiv.neg ℝ) σ = -σ := rfl
  simp only [hh,he,collide_swap]

theorem step_permute (W : Rate) (i j : Fin n) (F : Configuration n → ℝ)
    (V : Configuration n) (ρ : Equiv.Perm (Fin n)) :
    step W i j F (V ∘ ρ) = step W (ρ i) (ρ j) (fun Y => F (Y ∘ ρ)) V := by
  simp only [step,collide_permute,extract,Function.comp_apply]

theorem master_permute (W : Rate) (F : Configuration n → ℝ) (V : Configuration n)
    (ρ : Equiv.Perm (Fin n)) :
    master W F (V ∘ ρ) = master W (fun Y => F (Y ∘ ρ)) V := by
  simp only [master,step_permute]
  exact congrArg (_ * ·) (pairs_permute _ (fun i j => step_swap _ i j _ _) (fun i =>
    step_diagonal _ i _ _) ρ)

theorem step_integrable (hb : W.pair.Bounded L) (hf : Integrable F) (h : i ≠ j) :
    Integrable (step W i j F) := by
  rw [step_eq W h]
  exact (Rate.bounded_particle h hb).generator hf

theorem master_integrable (hb : W.pair.Bounded L) (hf : Integrable F) :
    Integrable (master W F) :=
  (integrable_pairs (H := fun i j => step W i j F)
    (fun _ _ h => step_integrable hb hf h.ne)).const_mul _

theorem master_mass (hb : W.pair.Bounded L) (hf : Integrable F) :
    (∫ V, master W F V) = 0 := by
  unfold master
  rw [integral_const_mul,integral_pairs (H := fun i j => step W i j F)
    (fun _ _ h => step_integrable hb hf h.ne)]
  have he (i j : Fin n) (h : i < j) : (∫ V, step W i j F V) = 0 := by
    rw [step_eq W h.ne]
    exact (Rate.bounded_particle h.ne hb).mass hf
  rw [pairs_agree he]
  simp [pairs]

theorem master_invariant (W : Rate) (g : Velocity × ℝ → ℝ) (V : Configuration n) :
    master W (g ∘ momentumEnergy) V = 0 := by
  simp [master,pairs,step,conserved]

end FengWangKac.Boltzmann
