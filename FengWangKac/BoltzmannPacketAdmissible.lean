import FengWangKac.BoltzmannPacketSites

/-! # Closure under differentiation and a uniform translated Gaussian majorant -/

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

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

structure Regular (B : ℝ) (P : ℝ → Velocity → E) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry P)
  bounds : ∀ n, Jet n (shape B) P

theorem regular_shape (B : ℝ) : Regular B (shape B) := by
  refine ⟨?_,fun N => shape_jet N B⟩
  change ContDiff ℝ ∞ (fun p : ℝ × Velocity =>
    exp (-(B*‖p.2‖^2 + √(1+p.1^2*‖p.2‖^2))))
  have hn := (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := ℝ) (F := Velocity)).norm_sq (𝕜 := ℝ)
  exact ((contDiff_const.mul hn).add
    ((contDiff_const.add ((contDiff_fst.pow 2).mul hn)).sqrt (by intro; dsimp; positivity))).neg.exp

theorem Regular.slice (hP : Regular B P₀) (R : ℝ) : ContDiff ℝ ∞ (P₀ R) :=
  hP.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem Regular.next (hP : Regular B P₀) : Regular B (fun R => fderiv ℝ (P₀ R)) := by
  refine ⟨?_,?_⟩
  · let F := fun p : ℝ × Velocity => P₀ p.1
    have h : ContDiff ℝ ∞ (Function.uncurry F) :=
      hP.smooth.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    exact h.fderiv contDiff_snd (by simp)
  intro n i hi
  simpa only [norm_iteratedFDeriv_fderiv] using hP.bounds (n+1) (i+1) (Nat.succ_le_succ hi)

theorem Regular.majorant (hP : Regular B P₀) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ × Velocity, Site a → ∀ v,
      ‖P₀ a.1 (v-a.2)‖ ≤ C * exp (-(1/512)*‖v‖^2) * charge a := by
  obtain ⟨A,hA,k,hk⟩ := (hP.bounds 0).value
  obtain ⟨D,hD,hd⟩ := polynomial_gaussian k (show (0:ℝ) < 1/32 by norm_num)
  refine ⟨A*D*exp 1,by positivity,fun a ha v => ?_⟩
  let x := v-a.2
  have hu := hd (size a.1 x) (size_pos ha.scale _).le
  refine (hk _ ha.scale x).trans ?_
  rw [abs_of_pos (shape_pos B a.1 x)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hA)
    (shape_pos B a.1 x).le) ?_
  have he : exp (1/32*size a.1 x^2) * shape B a.1 x ≤
      exp 1 * exp (-(1/512)*‖v‖^2) * charge a := by
    rw [shape,charge,← exp_add,← exp_add,← exp_add,exp_le_exp]
    unfold x
    linarith only [site_budget hB ha v]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (show 0 ≤ A*D by positivity)).trans_eq (by ring))
  exact le_of_eq (by ring)

end Packets

end FengWangKac.Boltzmann
