import FengWangKac.BoltzmannEntropyObservable

/-! # Dissipation control of sector observables and integrated drift -/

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

def entropyLoss (W : Rate) (F : Configuration n → ℝ) := dissipation W F baseThermal

namespace SectorLaw

theorem thermal_terms (hx : SectorLaw S x) (hs : Sector S R)
    (hw : W.pair.Bounded K) (k : Fin n) : FiniteProduction W x baseThermal k := by
  obtain ⟨_,_,hd⟩ := hx.band
  have h := baseThermal_bounds
  exact hs.finite_production hw baseThermal_density
    (fun v hv => log_bound (h.floor_pos R) ⟨h.local_floor hv,h.upper_const v⟩) hd k

theorem loss_nonneg (hx : SectorLaw S x) (hs : Sector S R)
    (hn : 2 ≤ n) (hw : W.pair.Bounded K) : 0 ≤ entropyLoss W x :=
  dissipation_nonneg (hx.thermal_terms hs hw (label₀ hn)) baseThermal_density hx.nonneg hn

theorem thermal_balance (hx : SectorLaw S x) (hs : Sector S R)
    (hn : 2 ≤ n) (hw : W.pair.Bounded K) (ht : 0 ≤ t) :
    let X := fun r => (particleForm hn hw).flow r x
    let D := fun r => entropyLoss W (X r)
    IntervalIntegrable D volume 0 t ∧
      normalizedEntropy x (tensorDensity baseThermal) -
        normalizedEntropy (X t) (tensorDensity baseThermal) = ∫ r in (0:ℝ)..t, D r ∧
      0 ≤ ∫ r in (0:ℝ)..t, D r := by
  obtain ⟨_,_,hd⟩ := hx.band
  simpa only [Form.flow_zero,entropyLoss] using hs.equilibrium_balance hd hx.symmetric
    baseThermal_equilibrium baseThermal_density (continuous_thermal 1 0).measurable
    baseThermal_bounds hn hw le_rfl ht

theorem drift (hx : SectorLaw S x) (hs : Sector S R) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hΦ : SectorObservable S Φ)
    (hc : ∀ V ∈ S, carreMean W Φ V ≤ D * Ψ V)
    (hi : Integrable (fun V => x V * Ψ V)) (s : ℝ) :
    s * ((n:ℝ)⁻¹ * expectation x (master W (S.indicator Φ))) ≤
      entropyLoss W x + s^2 * (D * expectation x Ψ) := by
  obtain ⟨C,hC⟩ := hΦ.restricted
  have hm := (hΦ.measurable.indicator hs.measurable).aestronglyMeasurable (μ := volume)
  have hu := drift_cost hn hw hx.integrable hx.nonneg hm hC baseThermal_equilibrium
    baseThermal_density (hx.thermal_terms hs hw (label₀ hn)) s
  refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  rw [expectation,expectation,← integral_const_mul]
  refine integral_mono_ae (carre_pairing hw hx.integrable hm hC).1 (hi.const_mul D) ?_
  filter_upwards [hx.support,hx.nonneg] with V hv hz
  by_cases he : x V = 0
  · simp [he]
  rw [hs.carre_eq _ _ (hv he),mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hc V (hv he)) hz

end SectorLaw

end FengWangKac.Boltzmann
