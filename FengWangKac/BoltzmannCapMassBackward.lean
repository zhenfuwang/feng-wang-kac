import FengWangKac.BoltzmannCapMassDescent

/-! # The backward parabolic cylinder from a subcritical terminal slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

theorem cylinder_gain (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hG : Charges b ν₀ G) (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hκ : 0 < κ)
    (hm : κ < m) (hK : 1 ≤ K) (ha : 0 < a) (har : a ≤ r) (hu : r ≤ 1)
    (hs : 0 ≤ s) (hst : s ≤ T)
    (hδ : rate γ ν₀ G K m κ * (T-s) ≤ a^ν₀/4)
    (hT : path u r T ≤ K*r^m/2)
    (h : ∀ t ∈ Icc s T, Growth (u t) a K m) :
    path u r s ≤ 3/4*(K*r^m) := by
  have hr := ha.trans_le har
  have he' : Ioc s T ⊆ Ioi (0:ℝ) := fun t ht => hs.trans_lt ht.1
  have hb' : Icc s T ⊆ Ici (0:ℝ) := fun t ht => hs.trans ht.1
  have hd : ∀ᵐ t ∂volume.restrict (Ioc s T),
      -deriv (path u r) t ≤ rate γ ν₀ G K m κ * (K*r^m)/a^ν₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono he' le_rfl) (path_ae hl hb hν hr hu)]
      with t ht hh
    obtain ⟨x,hx,hx'⟩ := hh
    have ht' := hs.trans ht.1.le
    rw [hx']
    exact descent (test_int hl hb hν ht' hr x) (hl.density t ht') hG S.soft
      ⟨hb.exponent.1,hν⟩ he hκ hm hK ha har hu hx (h t ⟨ht.1.le,ht.2⟩)
  refine (backward_step hst ((path_lip hl hr hu).mono hb') hd).trans ?_
  have hp : 0 < a^ν₀ := by positivity
  have h₁ : rate γ ν₀ G K m κ * (K*r^m)/a^ν₀ * (T-s) ≤ K*r^m/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ K*r^m by positivity)]
  linarith only [h₁,hT]

theorem cylinder (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hG : Charges b ν₀ G) (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hκ : 0 < κ)
    (hm : κ < m) (hK : 1 ≤ K) (ha : 0 < a) (hs : 0 ≤ s)
    (hδ : rate γ ν₀ G K m κ * (T-s) ≤ a^ν₀/4)
    (hT : Growth (u T) 0 (K/2) m) :
    ∀ t ∈ Icc s T, Growth (u t) a K m := by
  let E := ↥(Icc a (1:ℝ))
  have he' : Icc s T ⊆ Ici (0:ℝ) := fun t ht => hs.trans ht.1
  have hl' (i : E) := (path_lip hl (ha.trans_le i.property.1) i.property.2).mono he'
  have ht (i : E) : path u i T ≤ K*(i:ℝ)^m/2 := by
    have hr := ha.trans_le i.property.1
    exact (hT i hr hr.le i.property.2).trans_eq (by ring)
  have h₀ : 0 < K*a^m := by positivity
  have hk : 0 < (⟨S.modulus,S.modulus_pos.le⟩ : NNReal) := S.modulus_pos
  have hd := backward_family (Y := fun i : E => path u i) (A := fun i => K*(i:ℝ)^m)
    h₀ (fun i => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le i.property.1
      (hκ.trans hm).le) (zero_le_one.trans hK)) hk hl'
    (fun i => (ht i).trans (half_le_self (by
      have := ha.trans_le i.property.1
      positivity)))
  have h' : ∀ t ∈ Icc s T, ∀ i : E, path u i t ≤ K*(i:ℝ)^m := by
    apply hd
    intro z hz hh i
    refine cylinder_gain hl hb hG hν he hκ hm hK ha i.property.1 i.property.2
      (hs.trans hz.1) hz.2 ?_ (ht i) ?_
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hz.1 T)
        (rate_nonneg S.soft (zero_le_one.trans hG.size) hK hm ν₀)).trans hδ
    · exact fun t ht r _ hr hu => hh t ht ⟨r,hr,hu⟩
  exact fun t ht r _ har hu => h' t ht ⟨r,har,hu⟩

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
