import FengWangKac.BoltzmannAppendixJetCap

/-! # Addition and rescaling of the controlled velocity derivatives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem direction_scale (hf : Differentiable ℝ f) (c : ℝ) (z : Velocity) :
    D z (fun v => c * f v) = fun v => c * D z f v := by
  funext v
  change fderiv ℝ (c • f) v z = _
  rw [((hf v).hasFDerivAt.const_smul c).fderiv]
  rfl

namespace Guard

theorem add (hf : Guard n f K L R) (hg : Guard n g K' L R) :
    Guard n (fun v => f v + g v) (K+K') L R := by
  induction n generalizing f g K K' with
  | zero => exact hf.cap.add hg.cap
  | succ n ih =>
    refine ⟨hf.cap.add hg.cap,hf.diff.add hg.diff,fun i => ?_⟩
    rw [funext (D_add hf.diff hg.diff (basis i)),add_mul]
    exact ih (hf.direction i) (hg.direction i)

theorem scale (hf : Guard n f K L R) (c : ℝ) :
    Guard n (fun v => c * f v) (|c| * K) L R := by
  induction n generalizing f K with
  | zero => exact hf.cap.scale c
  | succ n ih =>
    refine ⟨hf.cap.scale c,(differentiable_const c).mul hf.diff,fun i => ?_⟩
    rw [direction_scale hf.diff,mul_assoc]
    exact ih (hf.direction i)

theorem zero (n : ℕ) (L : ℝ) (hR : 0 ≤ R) : Guard n (fun _ => 0) 0 L R := by
  have h : Cap (fun _ => 0) 0 R := ⟨continuous_const,le_rfl,hR,fun _ => by simp⟩
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨h,differentiable_const 0,fun i => ?_⟩
    have he : D (basis i) (fun _ : Velocity => (0 : ℝ)) = fun _ => 0 := by
      funext v
      rw [D,(hasFDerivAt_const (0:ℝ) v).fderiv]
      rfl
    rwa [he,zero_mul]

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Velocity → ℝ} {B : ι → ℝ}
    (hR : 0 ≤ R) (hf : ∀ i ∈ s, Guard n (A i) (B i) L R) :
    Guard n (fun v => ∑ i ∈ s, A i v) (∑ i ∈ s, B i) L R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n L hR
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem second (hf : Guard 2 f K L R) (v : Velocity) :
    ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ 3*(3*(K*L*L*shield R v)) :=
  second_basis_bound (by simpa using hf.smooth)
    (fun i j => ((hf.direction j).direction i).cap.le v)

end Guard

end Regularized
end Appendix

end FengWangKac.Boltzmann
