import FengWangKac.BoltzmannDissipativeTangent

/-! # Differentiating the squared probe for a bounded collision rate -/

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

def value (z : State n) (V : Configuration n) := cap (z V)

theorem value_meas (z : State n) : Measurable (value z) :=
  cap_cont.measurable.comp (Lp.stronglyMeasurable z).measurable

theorem value_ae (hz : Subunit z) : value z =ᵐ[volume] z :=
  hz.mono fun _ hv => cap_unit hv

theorem value_bound (z : State n) (V : Configuration n) : ‖value z V‖ ≤ 1 :=
  (Real.norm_of_nonneg (cap_range _).1).trans_le (cap_range _).2

theorem value_square (hz : Subunit z) :
    ∀ᵐ V, testSquare z V = (value z V)^2 := by
  filter_upwards [square_ae hz,value_ae hz] with V hv hw
  rw [hv,hw]

theorem dual_weight (hn : 2 ≤ n) (hw : W.pair.Bounded L) (hm : MemLp F 2)
    (hz : Subunit z) :
    ⟪weight (hm.toLp F) z,(particleForm hn hw).op z⟫_ℝ =
      -(∫ V, F V * value z V * master W (value z) V) := by
  have hi := MemLp.ae_eq (value_ae hz).symm (Lp.memLp z)
  have ht : hi.toLp (value z) = z := by
    apply Lp.ext
    exact hi.coeFn_toLp.trans (value_ae hz)
  have hp := particle_duality hn hw hi (Lp.memLp (weight (hm.toLp F) z))
  rw [ht,Lp.toLp_coeFn] at hp
  rw [real_inner_comm,hp]
  congr 1
  apply integral_congr_ae
  filter_upwards [weight_ae (hm.toLp F) z,hm.coeFn_toLp] with V hv hx
  rw [hv,hx]
  rfl

variable (B₀ : Fluctuation.Terminal n) (hn : 2 ≤ n) (hw : W.pair.Bounded L)

def moment (u : ℝ → Velocity → ℝ) (T t : ℝ) :=
  pairingL1 (testSquare (backward B₀ hn hw T t)) (tensorClass n (u t))

theorem moment_eq (hi : Integrable (u t)) (ht : t ≤ T) :
    moment B₀ hn hw u T t =
      ∫ V, tensorDensity (u t) V * value (backward B₀ hn hw T t) V ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [tensorClass_eq hi n,value_square (backward_subunit B₀ hn hw ht)] with V hv hx
  rw [hv,hx]

theorem moment_cont (h : P.Limit φ u) (T : ℝ) :
    ContinuousOn (moment B₀ hn hw u T) (Icc 0 T) := by
  intro t ht
  have ht' := ((tensor_hasDeriv h ht.1 n).continuousWithinAt.mono
    (show Icc (0:ℝ) T ⊆ Ici 0 from fun _ ha => ha.1))
  exact pairing_tendsto (square_cont (backward_continuous B₀ hn hw T).continuousWithinAt) ht'
    (mem_of_superset self_mem_nhdsWithin (fun _ ha =>
      square_unit (backward_subunit B₀ hn hw ha.2)))
    (square_unit (backward_subunit B₀ hn hw ht.2))

theorem moment_derivative (h : P.Limit φ u) (ht : t ∈ Ioo 0 T) (hp : PositiveDensity (u t)) :
    let z := backward B₀ hn hw T t
    HasDerivAt (moment B₀ hn hw u T)
      (pairingL1 (testSquare z) (tensorSlope n (u t) (Viscosity.flux b γ (u t))) -
        2 * ∫ V, tensorDensity (u t) V * value z V * master W (value z) V) t := by
  intro z
  have hd := ((particleForm hn hw).derivative B₀.test (T-t)).scomp t
    ((hasDerivAt_const t T).sub (hasDerivAt_id' t))
  simp only [Function.comp_def,zero_sub,neg_smul,one_smul,neg_neg] at hd
  have h₁ : HasDerivAt (backward B₀ hn hw T) ((particleForm hn hw).op z) t := hd
  have h₂ : ∀ᶠ s in 𝓝 t, Subunit (backward B₀ hn hw T s) := by
    filter_upwards [Iic_mem_nhds ht.2] with s hs
    exact backward_subunit B₀ hn hw hs
  have hv := tensor_tangent h ht hp h₁ h₂
  rw [dual_weight hn hw _ (backward_subunit B₀ hn hw ht.2.le),mul_neg,← sub_eq_add_neg] at hv
  exact hv

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
