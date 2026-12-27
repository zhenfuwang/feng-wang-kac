import FengWangKac.BoltzmannUniformSeries

/-! # Differentiating the Wild expansion against bounded measurable functions -/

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

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

theorem timed_derivative {a : ℕ → ℝ} {G : ℕ → ℕ → ℝ} (hb : Clock W L) (ht : 0 ≤ t)
    (ha : ∀ n, ‖a n‖ ≤ C) (hG : ∀ i j, ‖G i j‖ ≤ C)
    (hc : ∀ n : ℕ, ((n:ℝ)+1) • a (n+1) = ∑ i : Fin (n+1), G i.val (n-i.val)) :
    let r := 1-exp (-L*t)
    HasDerivAt (fun s => wildSum a (1-exp (-L*s)))
      (L • ((∑' i, ∑' j, (wildCoeff r i * wildCoeff r j) • G i j) - wildSum a r)) t := by
  intro r
  have hr : r ∈ Ico (0:ℝ) 1 := parameter_range hb ht
  have he : HasDerivAt (fun s => 1-exp (-L*s)) (L*(1-r)) t := by
    have h := (((hasDerivAt_id' t).const_mul (-L)).exp.const_sub 1)
    convert h using 1
    unfold r
    ring
  have h := (wildSum_derivative ha hr).scomp t he
  rw [wild_convolution hr hG hc,wildSum_eq a r]
  rw [mul_smul,smul_sub,smul_smul,← sq] at h
  exact h

variable [IsProbabilityMeasure μ]

theorem tree_recurrence (hb : Clock W L) (hf : Measurable f) (h : ∀ v, ‖f v‖ ≤ C)
    (n : ℕ) :
    ((n:ℝ)+1) • (∫ v, f v ∂tree W L μ (n+1)) =
      ∑ i : Fin (n+1), ∫ v, f v ∂update W L (tree W L μ i.val) (tree W L μ (n-i.val)) := by
  have hm (i : Fin (n+1)) :
      IsProbabilityMeasure (update W L (tree W L μ i.val) (tree W L μ (n-i.val))) := by
    haveI := tree_prob (μ := μ) hb i.val
    haveI := tree_prob (μ := μ) hb (n-i.val)
    exact Clock.update_prob hb
  rw [tree,mixture_integral (uniformCoeff_nonneg n) (uniformCoeff_sum n) hm hf h,
    tsum_fintype,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_inv_smul₀ (by positivity : (n:ℝ)+1 ≠ 0) _

theorem trajectory_integral (hb : Clock W L) (hf : Measurable f) (h : ∀ v, ‖f v‖ ≤ C)
    (ht : 0 ≤ t) :
    (∫ v, f v ∂trajectory W L μ t) =
      wildSum (fun n => ∫ v, f v ∂tree W L μ n) (1-exp (-L*t)) :=
  mixture_integral (wildCoeff_nonneg (parameter_range hb ht)) (wildCoeff_sum (parameter_range hb ht))
    (tree_prob hb) hf h

theorem trajectory_derivative (hb : Clock W L) (hf : Measurable f)
    (h : ∀ v, ‖f v‖ ≤ C) (ht : 0 ≤ t) :
    let ρ := trajectory W L μ t
    HasDerivWithinAt (fun s => ∫ v, f v ∂trajectory W L μ s)
      (L • ((∫ v, f v ∂update W L ρ ρ) - ∫ v, f v ∂ρ)) (Ici 0) t := by
  intro ρ
  let a := fun n => ∫ v, f v ∂tree W L μ n
  let G := fun i j => ∫ v, f v ∂update W L (tree W L μ i) (tree W L μ j)
  have ha (n) : ‖a n‖ ≤ C := by
    haveI := tree_prob (μ := μ) hb n
    exact prob_integral_bound h
  have hg (i j) : ‖G i j‖ ≤ C := by
    haveI := tree_prob (μ := μ) hb i
    haveI := tree_prob (μ := μ) hb j
    haveI := Clock.update_prob (μ := tree W L μ i) (ν := tree W L μ j) hb
    exact prob_integral_bound h
  have hd := timed_derivative hb ht ha hg (tree_recurrence hb hf h)
  have he := Clock.mixed hb (wildCoeff_nonneg (parameter_range hb ht))
    (wildCoeff_sum (parameter_range hb ht)) (tree_prob (μ := μ) hb) hf h
  unfold ρ
  rw [trajectory_integral hb hf h ht,show (∫ v, f v ∂update W L (trajectory W L μ t)
    (trajectory W L μ t)) = _ from he]
  exact hd.hasDerivWithinAt.congr (fun _ hs => trajectory_integral hb hf h hs)
    (trajectory_integral hb hf h ht)

end Uniformization

end FengWangKac.Boltzmann
