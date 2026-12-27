import FengWangKac.BoltzmannPacketTaylorProbe

/-! # The sharp short-time order under a single Taylor estimate for the reference curve -/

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

open Tilt

theorem taylor_expansion (hf : LogSlice f c C a A L)
    (hi : ∀ᶠ j in atTop, (velocityLaw f).real (separated (scale j/2)) ≤ tiny (scale j))
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (ht : 0 < T)
    (hu : ∀ t ∈ Icc (0:ℝ) T, PositiveDensity (u t))
    (he : QuadraticStart b γ f u T M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop, ∀ t ∈ window (scale j),
      PositiveDensity (u t) ∧ Expansion (velocityLaw f) (velocityLaw (u t)) b γ (scale j) t D := by
  haveI := velocityLaw_prob hf.density
  obtain ⟨B,_,hc⟩ := uniform_tests
  let D := max (B*rowCost b γ C) M
  have hd : M ≤ D := le_max_right _ _
  have hrw : B*rowCost b γ C ≤ D := le_max_left _ _
  refine ⟨D,he.nonneg.trans hd,?_⟩
  filter_upwards [hi,scale_top.eventually (time_contained ht),
    scale_top.eventually (eventually_ge_atTop (100:ℝ))] with j hj hT hR t hw
  let R := scale j
  have hr : 1 ≤ R := by unfold R; linarith only [hR]
  have hp := zero_lt_one.trans_le hr
  have hu' := hu _ (hT t hw)
  have he' := he.remainder _ (hT t hw)
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨(time_bounds hw).1.le,(time_bounds hw).2⟩
  have hm : (velocityLaw f).real (separated (7*R/10)) ≤ tiny R :=
    (measureReal_mono (high_subset hp)).trans hj
  obtain ⟨h₁,h₂⟩ := hc R hr
  refine ⟨hu',h₁.first_probe hf hb hγ hu' hr ht'
    (zone_meas R) (separated_meas _) (Subset.refl _) hm he' hrw he.nonneg hd,?_⟩
  intro z hz
  exact (h₂ z).first_probe hf hb hγ hu' hr ht' measurableSet_closedBall
    measurableSet_closedBall (outer_high hR hz) ((measureReal_mono (outer_high hR hz)).trans hm)
    he' hrw he.nonneg hd

theorem first_lower (hf : LogSlice f c C a A L) (hD : Data (velocityLaw f))
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (ht : 0 < T)
    (hu : ∀ t ∈ Icc (0:ℝ) T, PositiveDensity (u t))
    (he : QuadraticStart b γ f u T M) :
    Lower (fun _ hn => hf.datum.solution hn hb.folded hγ.nonpos)
      (fun _ t => velocityLaw (u t)) γ := by
  haveI := velocityLaw_prob hf.density
  obtain ⟨α,P,hα,hP,hi⟩ := hD
  obtain ⟨B,hB,hx⟩ := taylor_expansion hf (hi.mono fun _ h => h.transverse) hb hγ ht hu he
  refine lower_of_expansion hf hγ hb hα hB hP
    (hi.mono fun _ h => h.input hf.density) (hi.mono fun _ h => h.split) ?_
  filter_upwards [hx] with j hj t hw n _
  exact ⟨velocityLaw_prob (hj t hw).1,(hj t hw).2⟩

/-- A Gaussian lower envelope and the expansion at zero suffice for both
bounds. No positive-time weak equation or pointwise upper bound is needed. -/
theorem Example.taylor_window (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (ht : 0 < T)
    (hs : ShortReference u T α A) (he : QuadraticStart b γ f u T M) :
    CubicWindow (fun _ hn => h.slice.datum.solution hn hb.folded hγ.nonpos) u := by
  obtain ⟨P,hP,hv⟩ := he.cubic_rate hb hγ h.slice hs
  have hl := first_lower h.slice h.data hb hγ ht hs.density he
  exact hl.cubic_window ht hs.density hP (fun {_} hn => (hv hn).2)

end Packets

end FengWangKac.Boltzmann
