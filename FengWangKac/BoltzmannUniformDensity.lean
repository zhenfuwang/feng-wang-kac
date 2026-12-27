import FengWangKac.BoltzmannUniformTaylor

/-! # Propagation of absolute continuity through every collision tree -/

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

theorem projection_ac {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ρ : Measure Ω) (κ : Measure Ω') [SFinite κ] :
    (ρ.prod κ).map Prod.fst ≪ ρ := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs h
  rw [Measure.map_apply measurable_fst hs,show Prod.fst ⁻¹' s = s ×ˢ (univ : Set Ω') by
    ext x; simp,Measure.prod_prod,h,zero_mul]

theorem after_ac : events.map after ≪ (volume : Measure Pair) := by
  have he : after = Prod.fst ∘ reversal := funext fun z => (before_reverse z).symm
  rw [he,← Measure.map_map measurable_fst reversal.measurable,reversal_preserving.map_eq]
  exact projection_ac _ _

theorem trial_ac (W : Rate) (L : ℝ) (hp : π₀ ≪ volume) : trial W L π₀ ≪ volume := by
  have hr : weighted (π₀.prod surface) W ≪ events :=
    (withDensity_absolutelyContinuous _ _).trans (hp.prod Measure.AbsolutelyContinuous.rfl)
  have hh : weighted π₀ (hold W L) ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans hp
  have hg : (weighted (π₀.prod surface) W).map after ≪ volume :=
    (hr.map continuous_outgoing.measurable).trans after_ac
  exact (hh.add_left hg).smul_left _

theorem update_ac (W : Rate) (L : ℝ) (hm : μ ≪ volume) (hn : ν ≪ volume) :
    update W L μ ν ≪ volume :=
  ((trial_ac W L (hm.prod hn)).map measurable_fst).trans (projection_ac _ _)

theorem mixture_ac (hd : ∀ i, laws i ≪ volume) (weights : ι → ℝ) :
    mixture weights laws ≪ volume :=
  Measure.absolutelyContinuous_sum_left (fun i => (hd i).smul_left _)

theorem tree_ac (W : Rate) (L : ℝ) (h : μ ≪ volume) (n : ℕ) :
    tree W L μ n ≪ volume :=
  tree_induction W L (H := fun ν => ν ≪ volume) h (fun _ _ => update_ac W L)
    (fun _ _ hi => mixture_ac hi _) n

theorem trajectory_ac (W : Rate) (L : ℝ) (h : μ ≪ volume) (t : ℝ) :
    trajectory W L μ t ≪ volume :=
  mixture_ac (tree_ac W L h) _

theorem Equation.ac (e : Equation W curve) (h : Clock W L) (h₀ : curve 0 ≪ volume)
    (ht : 0 ≤ t) : curve t ≪ volume := by
  rw [e.eq_trajectory h ht]
  exact trajectory_ac _ _ h₀ _

end Uniformization

end FengWangKac.Boltzmann
