# PMC11484735 · Survival extrapolation, Base-case analysis Table 1, scenario analysis Table S9 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11484735/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

rows = [[[307168, 262377, 133171, 257724, 195531, 133171, 274578, 224783, 133171, 266399, 184473, 133171], [135, 136, 88, 106, 95, 88, 115, 112, 88, 112, 89, 88]], [[337266, 290594, 133171, 272665, 208567, 133171, 294846, 245420, 133171, 281666, 193735, 133171], [135, 136, 88, 106, 95, 88, 115, 112, 88, 112, 89, 88]], [[264965, 262377, 133171, 216671, 195531, 133171, 233011, 224783, 133171, 225281, 184473, 133171], [135, 136, 88, 106, 95, 88, 115, 112, 88, 112, 89, 88]], [[157163, 124183, 133171, 147819, 91726, 133171, 149057, 100978, 133171, 155978, 93211, 133171], [135, 136, 88, 106, 95, 88, 115, 112, 88, 112, 89, 88]], [[310023, 265232, 136025, 260578, 198386, 136025, 277433, 227638, 136025, 269254, 187328, 136025], [135, 136, 88, 106, 95, 88, 115, 112, 88, 112, 89, 88]], [[307168, 262377, 133171, 257724, 195531, 133171, 274578, 224783, 133171, 266399, 184473, 133171], [135, 137, 88, 107, 95, 88, 116, 112, 88, 112, 89, 88]], [[297546, 253834, 123816, 248101, 186989, 123816, 264956, 216240, 123816, 256777, 175930, 123816], [135, 136, 88, 106, 95, 88, 115, 112, 88, 112, 89, 88]], [[298810, 252874, 106015, 249463, 188772, 106015, 266538, 217431, 106015, 257281, 177325, 106015], [135, 136, 88, 106, 95, 88, 115, 112, 88, 112, 89, 88]], [[315526, 271880, 160027, 265984, 202291, 160326, 282618, 232135, 160326, 275518, 191621, 160326], [135, 136, 88, 106, 95, 88, 115, 112, 88, 112, 89, 88]], [[294180, 249151, 129732, 251899, 192346, 129732, 266860, 218539, 129732, 259059, 181899, 129732], [125, 126, 86, 102, 92, 86, 110, 107, 86, 107, 87, 86]], [[308092, 263337, 133236, 257938, 195601, 133236, 274935, 225020, 133236, 266730, 184520, 133236], [135, 137, 88, 106, 95, 88, 116, 112, 88, 112, 89, 88]]]
# Table 1 then Table S9 in printed order. Benefits measured in hundredths.
for j,(cost,q) in enumerate(rows):
    winner=1 if j==3 else 2
    for i in range(0,12,3):
        for k in range(3):
            if k==winner:continue
            c=cost[i+k]-cost[i+winner]
            b=q[i+k]-q[i+winner]
            for t in [1000,1500]:
                floor=s.Integer(c)-1-t*(b+1)
                if floor<=0:raise AssertionError((j,i,k,t))
                check('robust net margin '+str((j,i//3,k,t)),floor,c-1-t*(b+1))
check('text discrepancy',257724-133171-124533,20)
check('S9 lower threshold, worst displayed gain if durvalumab free',
    min(1000*(rows[3][1][i]-89)-(rows[3][0][i]-133171+1) for i in range(0,12,3)),192)

payload = dict(problem_id='tremelimumab-durvalumab-chemotherapy-f-21037tlcr24244', tool='SymPy', verified=True,
               source_sha256='209b9fe73d55e84c473f06e28e1b91989223df14c7dbc08416346242f3fa3bdb', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
