import FengWangKac.BoltzmannMatchingInputs

/-! # Creation of a stable observed edge from two isolated incoming labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Matching

def Robust (E : Set Pair) (R : ℝ) (p : Pair) :=
  ∀ x y : Velocity, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    (p.1+R⁻¹ • x,p.2+R⁻¹ • y) ∈ E

structure Creates (W : Rate) (D P Q : Set Velocity) (E : Set Pair) (R a : ℝ) : Prop where
  unmarked : ∀ v ∈ P, ∀ w ∈ Q, v ∉ D ∧ w ∉ D
  positive : 0 ≤ a
  hit : ∀ v ∈ P, ∀ w ∈ Q, ∃ S : Set Direction, MeasurableSet S ∧
    a ≤ (∫ σ in S, W ((v,w),σ) ∂surface) ∧
    ∀ σ ∈ S, Robust E R (outgoing (v,w) σ)

theorem jump_lower (hm : MeasurableSet A₁)
    (i j : Fin n) (R : ℝ) (V : Configuration n) (σ : Direction) :
    -2 ≤ jumpDiff i j (observable R A₁) V σ := by
  refine average_gain hm fun Y _ => ?_
  have hh : number Finset.univ A₁ (V+R⁻¹ • Y) ≤
      number Finset.univ A₁ (collide i j V σ+R⁻¹ • Y) + 2 :=
    change_two (i := i) (j := j) (fun k hk hl => by simp [collide_unaffected V σ hk hl]) _ _
  have hu : score A₁ (V+R⁻¹ • Y) ≤ score A₁ (collide i j V σ+R⁻¹ • Y) + 2 := by
    unfold score
    exact_mod_cast hh
  linarith only [hu]

theorem Remote.jump_nonneg (hr : Remote H₁ A₁) (hm : MeasurableSet A₁) (hE : Symmetric A₁)
    (hR : 1 ≤ R) (hi : V i ∉ H₁) (hj : V j ∉ H₁) (σ : Direction) :
    0 ≤ jumpDiff i j (observable R A₁) V σ :=
  hr.monotone hm hE hR hi hj (i := i) (j := j) (by simp) (by simp)
    (fun _ hk hl => (collide_unaffected V σ hk hl).symm)

theorem Remote.jump_gain (hr : Remote H₁ A₁) (hm : MeasurableSet A₁) (hE : Symmetric A₁)
    (hR : 1 ≤ R) (hij : i < j) (hi : V i ∉ H₁) (hj : V j ∉ H₁)
    (hg : Robust A₁ R (outgoing (extract i j V) σ)) :
    1 ≤ jumpDiff i j (observable R A₁) V σ := by
  refine average_gain hm fun Y hY => ?_
  have hi' := hr.isolated hE hR hi (V := V) (i := i) (by simp) hY
  have hj' := hr.isolated hE hR hj (V := V) (i := j) (by simp) hY
  have he : ((collide i j V σ+R⁻¹ • Y) i,(collide i j V σ+R⁻¹ • Y) j) ∈ A₁ := by
    rw [← extract_collide hij.ne V σ] at hg
    exact hg (Y i) (Y j) (hY i) (hY j)
  have hu := create hi' hj' (Y := collide i j V σ+R⁻¹ • Y)
    (fun k hk hl => by simp [collide_unaffected V σ hk hl]) hij he
  rw [le_sub_iff_add_le',score,score]
  exact_mod_cast hu

theorem jump_integrable (hw : W.pair.Bounded K) (hm : MeasurableSet A₁)
    (i j : Fin n) (R : ℝ) (V : Configuration n) :
    Integrable (fun σ => W (extract i j V,σ) * jumpDiff i j (observable R A₁) V σ) surface := by
  have hi : Integrable (fun σ => W (extract i j V,σ)) surface := hw.integrable _
  have hu : Continuous (collide i j V) :=
    (continuous_collide i j).comp (continuous_const.prodMk continuous_id)
  have hf : Measurable (jumpDiff i j (observable R A₁) V) :=
    ((observable_meas hm R).comp hu.measurable).sub measurable_const
  have hb (σ) : ‖jumpDiff i j (observable R A₁) V σ‖ ≤ (n:ℝ)/2 + n/2 :=
    (norm_sub_le _ _).trans (add_le_add (observable_norm hm _ _) (observable_norm hm _ _))
  simpa only [mul_comm] using hi.bdd_mul hf.aestronglyMeasurable ⟨_,hb⟩

end Matching

end FengWangKac.Boltzmann
