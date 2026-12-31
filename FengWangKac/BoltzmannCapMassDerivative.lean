import FengWangKac.BoltzmannCapMassMaximum

/-! # Almost everywhere derivative of the maximum over all centers -/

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

def path (u : ℝ → Velocity → ℝ) (r t : ℝ) := peak (u t) r

theorem path_nonneg (hl : S.Limit φ u) (hr : 0 < r) (hu : r ≤ 1) (ht : 0 ≤ t) :
    0 ≤ path u r t := by
  obtain ⟨x,hx⟩ := exists_peak hl ht hr hu
  exact (cap_nonneg (hl.density t ht) r x).trans_eq hx.eq.symm

theorem path_le (hl : S.Limit φ u) (hr : 0 < r) (hu : r ≤ 1) (ht : 0 ≤ t) :
    path u r t ≤ 1 := by
  obtain ⟨x,hx⟩ := exists_peak hl ht hr hu
  exact hx.eq.trans_le ((le_abs_self _).trans (sample_unit (hl.density t ht) (probe_cap hr) x))

theorem path_change (hl : S.Limit φ u) (hr : 0 < r) (hu : r ≤ 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    path u r s - path u r t ≤ velocityL1 (u s) (u t) := by
  obtain ⟨x,hx⟩ := exists_peak hl hs hr hu
  obtain ⟨y,hy⟩ := exists_peak hl ht hr hu
  rw [path,hx.eq,path,hy.eq]
  exact (sub_le_sub_left (hy x) _).trans ((le_abs_self _).trans
    ((probe_cap hr).sample_dist (hl.density _ hs) (hl.density _ ht) x))

theorem path_lip (hl : S.Limit φ u) (hr : 0 < r) (hu : r ≤ 1) :
    LipschitzOnWith ⟨S.modulus,S.modulus_pos.le⟩ (path u r) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq,abs_le']
  change _ ≤ S.modulus * _ ∧ _ ≤ S.modulus * _
  refine ⟨(path_change hl hr hu hs ht).trans (hl.lipschitz hs ht),?_⟩
  rw [neg_sub,abs_sub_comm]
  exact (path_change hl hr hu ht hs).trans (hl.lipschitz ht hs)

theorem path_deriv (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hr : 0 < r) (hu : r ≤ 1) (ht : 0 < t)
    (hx : AtPeak (u t) r x) (hd : DifferentiableAt ℝ (path u r) t) :
    deriv (path u r) t = motion b γ (u t) x r := by
  have hm : IsLocalMin (fun a => path u r a - sample (cap r) (u a) x) t := by
    filter_upwards [Ici_mem_nhds ht] with a ha
    obtain ⟨z,hz⟩ := exists_peak hl ha hr hu
    dsimp only [path]
    rw [hx.eq,hz.eq,sub_self]
    exact sub_nonneg.mpr (hz x)
  rw [← flux_test (test_int hl hb hν ht.le hr x) (hl.difference_integrable ht.le) hr]
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    (hd.hasDerivAt.sub (sample_deriv hl ht (probe_cap hr) x)))

theorem path_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hr : 0 < r) (hu : r ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ x, AtPeak (u t) r x ∧
      deriv (path u r) t = motion b γ (u t) x r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (path_lip hl hr hu).ae_differentiableWithinAt_of_mem_real]
    with t ht hd
  have ht' := mem_Ioi.mp ht
  have hh := (hd (mem_Ici.mpr ht'.le)).differentiableAt (Ici_mem_nhds ht')
  obtain ⟨x,hx⟩ := exists_peak hl ht'.le hr hu
  exact ⟨x,hx,path_deriv hl hb hν hr hu ht' hx hh⟩

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
