import FengWangKac.BoltzmannHSUoTracking

/-! # Intrinsic characterization of the exceptional times -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
/-- Positive times at which no full neighborhood has a common essential
velocity bound. This set uses only the limit curve. -/
def singular (u : ℝ → Velocity → ℝ) := {t | 0 < t ∧ ¬ LocallyBounded u t}

theorem local_ceiling (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (ht : 0 < t) (hu : LocallyBounded u t) :
    ∃ δ > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ Metric.ball t δ, ∀ v, S.path (φ n) s v ≤ M := by
  obtain ⟨d,hd,Z,hZ,he⟩ := hu
  obtain ⟨r,hr,hr'⟩ := exists_between (by positivity : 0 < min t d / 2)
  have ha : 2*r < t := by linarith only [hr',min_le_left t d]
  have hi : 2*r < d := by linarith only [hr',min_le_right t d]
  have h₀ : 0 ≤ t-2*r := by linarith
  have hull (s) (hs : s ∈ Icc (t-2*r) (t+r)) : ∀ᵐ v, u s v ≤ Z := by
    apply he
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hs.1,hi],by linarith only [hs.2,hi,hr]⟩
  obtain ⟨M,hM,hm⟩ := segment_ceiling H hb h hZ h₀ hr
    (by linarith : t-2*r+r ≤ t+r) hull
  refine ⟨r,hr,M,hM,?_⟩
  filter_upwards [hm] with n hn s hs
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
  exact hn s ⟨by linarith only [hs.1],by linarith only [hs.2]⟩

theorem singular_eq (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) : singular u = {t | 0 < t ∧ Burst (S.path ∘ φ) t} := by
  ext t
  constructor
  · exact fun ⟨ht,he⟩ => ⟨ht,Classical.byContradiction fun hn => he (local_bound h ht hn)⟩
  rintro ⟨ht,he⟩
  refine ⟨ht,fun hu => ?_⟩
  obtain ⟨δ,hδ,M,_,hm⟩ := local_ceiling H hb h ht hu
  obtain ⟨n,hn,s,hs,v,hv⟩ := (hm.and (he δ hδ M)).exists
  exact hv.not_ge (hn s hs v)

theorem singular_bounds (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) :
    IsCompact (singular u) ∧ volume (singular u) = 0 ∧
      dimH (singular u) ≤ ENNReal.ofReal (σ/ν₀) := by
  rw [singular_eq H hb h]
  exact ⟨scheme_compact H hb S φ,scheme_null H hb S φ,scheme_dimension H hb S φ⟩

theorem burst_stable (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (ht : 0 < t) (he : ¬ Burst (S.path ∘ φ) t) :
    ∃ δ > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ Metric.ball t δ, ∀ v, S.path (φ n) s v ≤ M :=
  local_ceiling H hb h ht (local_bound h ht he)

end FengWangKac.Boltzmann.Continuation.Partial
