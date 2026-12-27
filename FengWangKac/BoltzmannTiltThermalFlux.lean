import FengWangKac.BoltzmannTiltLowFlux

/-! # Replace the initial product flux by thermal entropy loss and an additive drift -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

theorem equilibrium_flux (hs : Sector S R) (hx : SectorLaw S x₀)
    (hn : 2 ≤ n) (hw : W.pair.Bounded D) :
    (n:ℝ)⁻¹ * flux W x₀ baseThermal = -entropyLoss W x₀ := by
  have he := baseThermal_equilibrium.production_eq baseThermal_density hn hx.symmetric
    (hx.thermal_terms hs hw (label₀ hn))
  simpa only [flux,production,normalization,mul_assoc,projection,excess,marginalMean,
    baseThermal_equilibrium.ratio baseThermal_density,sub_self,mul_zero,integral_zero,
    zero_mul,sub_zero,entropyLoss] using he

theorem flux_shift (hs : Sector S R) (hx : SectorLaw S x₀)
    (hn : 2 ≤ n) (hw : W.pair.Bounded D) (hf : LogSlice f c C a A L) :
    flux W x₀ f = flux W x₀ baseThermal -
      expectation x₀ (master W (S.indicator (sampleSum (initialLog f)))) := by
  obtain ⟨_,_,hd⟩ := hx.band
  have h₀ := baseThermal_bounds
  have h₁ := hs.log_ratio_L2 baseThermal_density (fun v hv =>
    log_bound (h₀.floor_pos R) ⟨h₀.local_floor hv,h₀.upper_const v⟩) hd
  have h₂ := (SectorObservable.initial hs hf).l2 hs
  let y := h₁.toLp _
  let z := h₂.toLp _
  have hy : ⇑y =ᵐ[volume] fun X => log (likelihood x₀ (tensorDensity baseThermal) X) :=
    h₁.coeFn_toLp
  have hz : ⇑z =ᵐ[volume] S.indicator (sampleSum (initialLog f)) := h₂.coeFn_toLp
  have hu : ⇑(y-z) =ᵐ[volume] fun X => log (likelihood x₀ (tensorDensity f) X) := by
    filter_upwards [Lp.coeFn_sub y z,hy,hz,
      log_ratio_ae hd (tensorDensity_pos baseThermal_density.pos),
      log_ratio_ae hd (tensorDensity_pos hf.density.pos)] with X he hY hZ ha hb
    rw [he,Pi.sub_apply,hY,hZ,← ha,← hb,localLog,localLog]
    by_cases hv : X ∈ S
    · simp only [indicator_of_mem hv,log_tensor hf.density,log_tensor baseThermal_density,
        sampleSum,initialLog,logDensity,Finset.sum_sub_distrib]
      ring
    simp [hv]
  have he := hs.logarithmic_test hn hw hf.density (fun v hv =>
    log_bound (hf.bounds.floor_pos R) ⟨hf.bounds.local_floor hv,hf.bounds.upper_const v⟩) hd hu
  have hb := hs.logarithmic_test hn hw baseThermal_density (fun v hv =>
    log_bound (h₀.floor_pos R) ⟨h₀.local_floor hv,h₀.upper_const v⟩) hd hy
  unfold flux expectation
  rw [← he,inner_sub_right,hb,inner_neg_left,particle_test hn hw x₀ h₂,neg_neg]

theorem thermal_flux (hs : Sector S R) (hx : SectorLaw S x₀)
    (hn : 2 ≤ n) (hw : W.pair.Bounded D) (hf : LogSlice f c C a A L) :
    (n:ℝ)⁻¹ * flux W x₀ f = -entropyLoss W x₀ -
      (n:ℝ)⁻¹ * expectation x₀ (master W (S.indicator (sampleSum (initialLog f)))) := by
  rw [flux_shift hs hx hn hw hf,mul_sub,equilibrium_flux hs hx hn hw]

end Tilt

end Matching

end FengWangKac.Boltzmann
