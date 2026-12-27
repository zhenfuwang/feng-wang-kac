import FengWangKac.BoltzmannParticleCarre

/-! # Locally bounded observables on invariant energy sectors -/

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

structure SectorObservable (S : Set (Configuration n)) (Φ : Configuration n → ℝ) : Prop where
  measurable : Measurable Φ
  bounded : ∃ C : ℝ, ∀ V ∈ S, |Φ V| ≤ C

theorem SectorObservable.restricted (h : SectorObservable S Φ) :
    ∃ C : ℝ, ∀ V, ‖S.indicator Φ V‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.bounded
  refine ⟨max 0 C,fun V => ?_⟩
  by_cases hv : V ∈ S
  · rw [indicator_of_mem hv,Real.norm_eq_abs]
    exact (hC V hv).trans (le_max_right _ _)
  rw [indicator_of_notMem hv,norm_zero]
  exact le_max_left _ _

theorem SectorObservable.l2 (h : SectorObservable S Φ) (hs : Sector S R) :
    MemLp (S.indicator Φ) 2 := by
  obtain ⟨C,hC⟩ := h.restricted
  refine memLp_supported (S := S) (B := C) hs.measurable hs.finite
    (h.measurable.indicator hs.measurable).aestronglyMeasurable ?_
  filter_upwards with V
  by_cases hv : V ∈ S
  · simpa [hv] using hC V
  simp [hv]

theorem SectorObservable.sample (hs : Sector S R) (hm : Measurable g)
    (hb : ∃ C : ℝ, ∀ v, ‖v‖ ≤ R → |g v| ≤ C) : SectorObservable S (sampleSum g) := by
  obtain ⟨C,hC⟩ := hb
  exact ⟨measurable_sampleSum hm,n*C,fun V hv => label_bound V
    (fun i => hC _ (hs.bounded V hv i))⟩

theorem SectorObservable.moment (hs : Sector S R) (hγ : VerySoft γ) :
    SectorObservable S (sampleSum (softMoment γ)) := by
  refine sample hs (continuous_softMoment _).measurable ⟨(1+R^2)^2,fun v hv => ?_⟩
  rw [abs_of_pos (softMoment_pos _ _)]
  exact (softMoment_upper hγ v).trans (pow_le_pow_left₀ (linearEnergy_pos v).le
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hv 2)) 2)

theorem SectorObservable.logarithm (hs : Sector S R) (hf : LogSlice f c C a A L) :
    SectorObservable S (sampleSum (logDensity f)) := by
  refine sample hs hf.continuous.measurable.log
    ⟨max |log (gaussianFloor c A R)| |log C|,fun v hv => ?_⟩
  exact log_bound (hf.bounds.floor_pos R)
    ⟨hf.bounds.local_floor hv,hf.bounds.upper_const v⟩

theorem Sector.carre_eq (hs : Sector S R) (W : Rate) (Φ : Configuration n → ℝ)
    (hv : V ∈ S) :
    carreMean W (S.indicator Φ) V = carreMean W Φ V := by
  rw [carreMean,carreMean]
  congr 1
  apply pairs_agree
  intro i j _
  simp only [carreStep,indicator_of_mem hv,indicator_of_mem ((hs.invariant V i j _).mpr hv)]

end FengWangKac.Boltzmann
