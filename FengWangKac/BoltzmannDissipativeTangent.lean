import FengWangKac.BoltzmannDissipativeContinuity

/-! # A product rule for squared backward observables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}

theorem difference (z : State n) (hx : Subunit x) (hy : Subunit y₀) :
    ⟪z,testSquare x⟫_ℝ - ⟪z,testSquare y₀⟫_ℝ =
      ⟪weight z x + weight z y₀,x-y₀⟫_ℝ := by
  rw [← inner_sub_right,pairing,pairing]
  apply integral_congr_ae
  filter_upwards [hx,hy,square_ae hx,square_ae hy,Lp.coeFn_sub (testSquare x) (testSquare y₀),
    Lp.coeFn_sub x y₀,Lp.coeFn_add (weight z x) (weight z y₀),weight_ae z x,weight_ae z y₀]
    with V ha hb ha' hb' h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,h₄,h₅,ha',hb',cap_unit ha,cap_unit hb]
  ring

theorem fixed_tangent (z : State n) (hx : HasDerivAt X x t)
    (hb : ∀ᶠ s in 𝓝 t, Subunit (X s)) :
    HasDerivAt (fun s => ⟪z,testSquare (X s)⟫_ℝ)
      (2 * ⟪weight z (X t),x⟫_ℝ) t := by
  have ht := weight_cont z hx.continuousAt.tendsto
  have ha := hb.self_of_nhds
  have hu := ht.add_const (weight z (X t))
  rw [hasDerivAt_iff_tendsto_slope] at hx ⊢
  have hv := (hu.mono_left nhdsWithin_le_nhds).inner (𝕜 := ℝ) hx
  rw [inner_add_left,← two_mul] at hv
  refine hv.congr' ?_
  filter_upwards [hb.filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))] with s hs
  rw [slope_def_module,slope_def_module,real_inner_smul_right,smul_eq_mul,difference z hs ha]

theorem tensor_tangent (h : P.Limit φ u) (ht : t ∈ Ioo 0 T) (hp : PositiveDensity (u t))
    (hx : HasDerivAt X x t) (hb : ∀ᶠ s in 𝓝 t, Subunit (X s)) :
    HasDerivAt (fun s => pairingL1 (testSquare (X s)) (tensorClass n (u s)))
      (pairingL1 (testSquare (X t)) (tensorSlope n (u t) (Viscosity.flux b γ (u t))) +
        2 * ⟪weight ((tensor_two h ht.1.le hp n).toLp (tensorDensity (u t))) (X t),x⟫_ℝ) t := by
  have hm := tensor_two h ht.1.le hp n
  let F := tensorDensity (N := n) (u t)
  have ha (s) : pairingL1 (testSquare (X s)) (tensorClass n (u t)) =
      ⟪hm.toLp F,testSquare (X s)⟫_ℝ := by
    rw [pairingL1,pairing]
    refine integral_congr_ae ?_
    filter_upwards [tensorClass_eq hp.integrable n,hm.coeFn_toLp] with V hv hv'
    rw [hv,hv']
  refine pairing_derivative (square_cont hx.continuousAt.tendsto)
    ((tensor_hasDeriv h ht.1.le n).hasDerivAt (Ici_mem_nhds ht.1))
    (hb.mono fun _ hs => square_unit hs) ?_
  simp_rw [ha]
  exact fixed_tangent _ hx hb

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
