import FengWangKac.BoltzmannApproxHeightWindow

/-! # Velocity bounds on compact regular sets and the exact singularity criterion -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ApproximationHeight
open Partial Fisher.LocalCap ApproximationCaps

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {K' : ℝ}

variable {E : Set ℝ}

theorem neighborhood (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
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
  obtain ⟨M,hM,hm⟩ := segment hν hb h hZ h₀ hr hull
  refine ⟨r,hr,M,hM,?_⟩
  filter_upwards [hm] with n hn s hs
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
  exact hn s ⟨by linarith only [hs.1],by linarith only [hs.2]⟩

theorem singular_iff_burst (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) : singular u = {t | 0 < t ∧ Burst (S.path ∘ φ) t} := by
  ext t
  constructor
  · exact fun ⟨ht,he⟩ => ⟨ht,Classical.byContradiction fun hn => he (local_bound h ht hn)⟩
  rintro ⟨ht,he⟩
  refine ⟨ht,fun hu => ?_⟩
  obtain ⟨δ,hδ,M,_,hm⟩ := neighborhood hν hb h ht hu
  obtain ⟨n,hn,s,hs,v,hv⟩ := (hm.and (he δ hδ M)).exists
  exact hv.not_ge (hn s hs v)

theorem eventually_on (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hc : IsCompact E) (he : E ⊆ Ici 0) (hs : Disjoint E (singular u)) :
    ∃ M > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ E, ∀ v, S.path (φ n) t v ≤ M := by
  refine hc.induction_on (p := fun E => ∃ M > (0:ℝ),
    ∀ᶠ n in atTop, ∀ t ∈ E, ∀ v, S.path (φ n) t v ≤ M) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,Eventually.of_forall (by simp)⟩
  · rintro s t hst ⟨M,hM,hm⟩
    exact ⟨M,hM,hm.mono fun _ hn r hr => hn r (hst hr)⟩
  · rintro s t ⟨M,hM,hm⟩ ⟨N,hN,hn⟩
    refine ⟨max M N,lt_max_of_lt_left hM,?_⟩
    filter_upwards [hm,hn] with n hi hj r hr v
    rcases hr with hr|hr
    · exact (hi r hr v).trans (le_max_left _ _)
    exact (hj r hr v).trans (le_max_right _ _)
  intro t ht
  rcases (show 0 ≤ t from he ht).eq_or_lt with hx|hx
  · subst t
    obtain ⟨M,hM,T,hT,hi⟩ := scheme_initial hb S
    refine ⟨Icc 0 T,?_,M,hM,Eventually.of_forall (fun n => hi (φ n))⟩
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio T,Iio_mem_nhds hT,
      fun _ hr => ⟨he hr.2,le_of_lt hr.1⟩⟩
  have hh : LocallyBounded u t := Classical.byContradiction fun hu =>
    disjoint_left.mp hs ht ⟨hx,hu⟩
  obtain ⟨δ,hδ,hh⟩ := neighborhood hν hb h hx hh
  exact ⟨Metric.ball t δ,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ),hh⟩

theorem bounded_on (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hc : IsCompact E) (he : E ⊆ Ici 0) (hs : Disjoint E (singular u)) :
    ∃ M > (0:ℝ), ∀ n, ∀ t ∈ E, ∀ v, S.path (φ n) t v ≤ M := by
  obtain ⟨M,hM,hm⟩ := eventually_on hν hb h hc he hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  obtain ⟨T,hT⟩ := hc.bddAbove
  have ht (n : ℕ) : ∃ K : ℝ, ∀ t ∈ E, ∀ v, S.path (φ n) t v ≤ K := by
    obtain ⟨_,K,_,_,_,hu⟩ := S.regular (φ n) (max T 0) (le_max_right _ _)
    exact ⟨K,fun t ht => (hu.slice t ⟨he ht,(hT ht).trans (le_max_left _ _)⟩).bounds.upper_const⟩
  choose K hk using ht
  obtain ⟨B,hB⟩ := ((finite_Iio N).image K).exists_le
  refine ⟨max M B,lt_max_of_lt_left hM,fun n t ht v => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact (hk n t ht v).trans ((hB _ ⟨n,hn,rfl⟩).trans (le_max_right _ _))
  exact (hN n hn t ht v).trans (le_max_left _ _)

end ApproximationHeight
end FengWangKac.Boltzmann.Continuation.Viscosity
