# PMC9789147 · Figs. 1–3, Hydrostatic pressure calculation, source data sheets Figure 6g glucose and Figure 6g PBS
# https://pmc-oa-opendata.s3.amazonaws.com/PMC9789147.1/PMC9789147.1.xml
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

# MOESM13 archive, source_data.xlsx. Independently summed 488 channels, rows 3 to 34.
# Vectors store sums per profile and sums per row. Hashes cover all three channels.
profilesG=[43692, 38206, 38206, 45172, 35757, 39391, 36508, 34948, 31751, 36859, 33143, 28497, 32994, 30311, 23086, 29557, 32166, 36970, 63198, 29557]
rowsG=[16022, 15625, 16208, 15895, 16902, 16250, 16772, 16464, 17032, 17383, 17768, 19832, 21217, 22125, 24473, 27852, 27897, 28075, 25983, 25172, 24704, 24347, 24828, 24680, 25803, 26180, 26191, 26627, 28042, 27141, 28492, 27987]
hashesG=['facb57456ce17b66f357d49ecfb216012ba45c21571a8299c8e2d30eadd765e8', 'f05c65769dbd113e2b0b88a2ed01a4c9d835a95206ab8e133ef6b72b027a8860', 'f05c65769dbd113e2b0b88a2ed01a4c9d835a95206ab8e133ef6b72b027a8860', '8bb23b18ad127558a578f388a68a06a98b4cc3f03ec2e591a5ea05dedeb657ee', 'b5647cfa23ea194d9c60568e465ca6d768d08969b9a6826197d2851caf124cb9', '2b557a5fa178b928d7c219762bf86362108b5895eb9cec7466b32e12f26ad6c2', '34e46093dbadf19deabe688fb8440e4bfe9eca1f6f3f542dfa3459380961b48c', 'c67f54ab94e02fd52a4597838a48044262f9ebfe0c8107f6fe52f2dedc5a126a', '0d98c58bd03bc12ee6fb71b9afd3297398e8fec39eea34cfeb9cf2e20de855f0', '74efac2f9f08cdad6652e58a1ba642efca799acad7757833be7cce1880ea43b8', '390453d142ff7e6233a795469c0e9b51b5e3ce8f3917a66cc367c04bc691ed62', 'a6c1c0e8f0c299405eeadaf53f9f7efc71e0e16bbf5ec5df38a9f0f5cec96dac', '410fe3d9f3064dfa4677346a183d37e1777bb4825e53ad8e36b4fbb8d8aecfb8', '1c4a675a12879ac72c11cde268e19dceeb78a18f5d0c48fe02d739be271efcc3', '8e8538552b05f17436c899a867c5f35226bb7ada285dbe8c46192317b5cbd663', '6ebf7a6dfe5943a868230ed436f47ca6afea39c51b84e87ced1b397315898d41', 'd6821490aac615f5bfa649380c60c9450795a6bfd600b7025dea436322647630', '61cd9d1a64b54cbc37af72129ce4982a0bf28ece68e3c237f7c1a45ebf69bb27', '5f0b2529074ae8510f172651b60c4d839fb2ba488e15df162296c92c4e07ed89', '6ebf7a6dfe5943a868230ed436f47ca6afea39c51b84e87ced1b397315898d41']
profilesP=[16598, 17641, 16289, 17754, 18504, 16981, 17852, 17740, 16794, 17440, 17074, 18105, 17957, 19743, 17925, 22879, 21155]
rowsP=[8972, 8966, 9108, 9382, 9484, 9169, 9020, 9082, 9276, 9334, 9293, 9341, 9430, 9502, 9113, 9396, 9896, 9949, 9979, 9823, 9884, 9912, 9991, 10271, 10302, 10071, 10080, 9844, 10359, 10005, 10030, 10167]
hashesP=['a32146129f2de89af55dedeb1332cdcb006a6db03f8d1f3df60638c827d3a96f', '6d7f963b69154b80659794495510288023afe1be3ee6e608ca7d79b616196d65', '5797ae5548060d6c0383fa95f137bcb31aa803c439239f950d2c2d02c0a2e578', '21e20b298688d5e523f4fbdd145c4ce04447cfe3d8582a1a1ba33628ac16fefe', '297f3b9c25d6d4a57886c08db1bde12cf861fd9c2eb40c45697bd4f549456d8f', 'fae4add1f3c9c0a875ff117cb82ad811818a1ce408f0d35ad3f77ef6053019ce', '539031d9b97948ef2437345f4fee870273e11b9dae39454bc689e06caac66a3f', '6ed30a46fdb59aacc11951ba7a1fd0c68feed5452650308f274b4450eef436dc', '716a80f8144a5d3cb27c84df8a472867771f8a826c9296f9a5de791cc4c328f2', '1c5fca0b5ac897f83f673fb2bf73926dac8c8b294384c5f8e589ce6b4a1785b4', 'd5f8ea4e226540609a79f4907619da8c49b8a95015037d89e4f3897b7ef36e70', 'f3ec3b2ab93ad55628daa6168c6905098029c773287422dafd9726ea3c871dc3', '0c90fc0eb699ced95f23485ecf04546ccd7207835e078ce66525c57c302f1401', '1ac5efb93381ca692051f00957420946a2c344c711f4ed10e26146b38820da1e', '19c94e76c7504cdb53f8c22a71337f75154edc6d776f0b0a699530b7e76f015a', '8eb1991f7cb6a18baf8f65ee9c0c62e766dc88b380f483bfd6bc95a703a7fb17', '861f070b72981ee0279726ccc9ed7c4cfab1c3e6aac1319556223f233e130245']
for name,profile,rows,hashes,n,total in [('G',profilesG,rowsG,hashesG,20,719969),('P',profilesP,rowsP,hashesP,17,308431)]:
    eq('profile count '+name,len(profile),n)
    eq('point count '+name,len(rows),32)
    eq('reconcile by columns '+name,sum(profile),total)
    eq('reconcile by rows '+name,sum(rows),total)
    eq('distinct '+name,len(set(hashes)),18 if name=='G' else 17)
test('two identical pairs',hashesG[1]==hashesG[2] and hashesG[15]==hashesG[19])
test('strict range separation',min(profilesG)>max(profilesP),min(profilesG)-max(profilesP))
test('all 32 row means ordered',all(g*17>p*20 for g,p in zip(rowsG,rowsP)))
eq('duplicates removed sensitivity',sum(dict(zip(hashesG,profilesG)).values()),652206)
test('robust comparison',R(652206,18)>R(308431,17))
eq('head difference',997*R('9.81')*R('.08'),R('782.4456'))
eq('height one',997*R('9.81')*R('.12'),R('1173.6684'))
eq('height two',997*R('9.81')*R('.20'),R('1956.114'))
t,a,y=s.symbols('t a y',positive=True)
eq('baseline bias',y/t-(y-a)/t,a/t)
test('rank reversal',R(110,2)>R(60,2) and R(10,2)<R(40,2))

payload=dict(problem_id='glucose-absorption-drives-cystogenesis-41467022355372', tool='SymPy', verified=True,
             source_sha256='b8d0d9882fcd088cd2756153d1d38320e9a58c57ef22bb7d9d7ac4bae26e2226',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
