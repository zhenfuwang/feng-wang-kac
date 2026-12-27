import FengWangKac.BoltzmannUniformHard
import FengWangKac.BoltzmannCollisionCongr

/-! # Particle laws, relative entropy and decay under one-particle a.e. equality -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}
variable {u' : ℝ → Velocity → ℝ}

theorem tensor_ae (h : f =ᵐ[volume] g) (n : ℕ) :
    tensorDensity (N := n) f =ᵐ[volume] tensorDensity g := by
  filter_upwards [ae_all_labels (n := n) h] with V hv
  exact Finset.prod_congr rfl fun i _ => hv i

theorem LocalSolution.congr (hX : LocalSolution W f C a X) (h : f =ᵐ[volume] g) :
    LocalSolution W g C a X := by
  have he := tensor_ae h n
  refine ⟨hX.initial.trans he,fun t ht => ?_,hX.derivative⟩
  have hi := hX.law t ht
  refine ⟨hi.integrable,hi.bounds,hi.mass,hi.symmetric,hi.joint.trans ?_⟩
  unfold momentumEnergyLaw
  exact congrArg (Measure.map momentumEnergy)
    (withDensity_congr_ae (he.mono fun _ hv => congrArg ENNReal.ofReal hv))

theorem tensor_entropy_congr (F : Configuration n → ℝ) (h : f =ᵐ[volume] g) :
    normalizedEntropy F (tensorDensity f) = normalizedEntropy F (tensorDensity g) := by
  unfold normalizedEntropy
  exact congrArg ((n:ℝ)⁻¹ * ·) (integral_congr_ae ((tensor_ae h n).mono fun V hv => by
    rw [entropyDensity,entropyDensity,hv]))

theorem tensor_pair_congr (hF : EntropyPair F (tensorDensity f)) (h : f =ᵐ[volume] g) :
    EntropyPair F (tensorDensity g) := by
  have he := tensor_ae h n
  exact ⟨hF.nonneg,(hF.pos.and he).mono fun V hv => hv.1.trans_eq hv.2,hF.mass,
    (integral_congr_ae he).symm.trans hF.reference_mass,hF.integrable.congr
      (he.mono fun V hv => by rw [entropyDensity,entropyDensity,hv])⟩

theorem ExponentialRelaxation.congr (hr : ExponentialRelaxation u g d M l L D δ)
    (h : ∀ t, 0 ≤ t → u t =ᵐ[volume] u' t) :
    ExponentialRelaxation u' g d M l L D δ := by
  refine { hr with distance := ?_ }
  intro t ht
  refine le_trans (le_of_eq ?_) (hr.distance t ht)
  exact integral_congr_ae ((h t ht).mono fun v hv => by simp only [hv])

theorem SphereRates.congr (hr : SphereRates s K M r X u)
    (h : ∀ t, 0 ≤ t → u t =ᵐ[volume] u' t) : SphereRates s K M r X u' := by
  have ht (t : ℝ) (ht : 0 ≤ t) :
      normalizedEntropy (X t) (tensorDensity (u' t)) ≤ M * exp (-r*√(log n)) :=
    (tensor_entropy_congr (X t) (h t ht)).symm.le.trans (hr.pointwise t ht)
  refine ⟨fun t h₀ => tensor_pair_congr (hr.entropy t h₀) (h t h₀),fun t h₀ =>
    (tensor_entropy_congr (X t) (h t h₀)).symm.le.trans (hr.finite t h₀),ht,
    csSup_le ⟨_,0,left_mem_Ici,rfl⟩ ?_⟩
  rintro _ ⟨t,h₀,rfl⟩
  exact ht t h₀

end FengWangKac.Boltzmann
